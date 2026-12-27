"""Generate publication-quality 3-panel vector figure illustrating the proof pipeline:
  (a) Ascent Spanning-Tree Reduction (Lemma 1)
  (b) Vertex-Coning Tetrahedralization (Section 2.2)
  (c) Adaptive Simplex Bisection & Dual SOS Certification (Proposition 1)
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Polygon
import matplotlib.patheffects as pe

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Computer Modern Roman", "CMU Serif", "DejaVu Serif"],
    "mathtext.fontset": "cm",
    "font.size": 8.5,
    "axes.linewidth": 0.6,
})

# ---------------------------------------------------------------------------
# Exact 3D convex hexahedron (tapered cube) with strictly increasing ||v_k||
# along every edge of the illustrative ascent spanning tree rooted at v_apex.
# ---------------------------------------------------------------------------
raw_V = np.array([
    [-0.95, -0.95, -0.90],  # 0 (closest to G)
    [ 1.05, -0.85, -0.85],  # 1
    [ 0.95,  1.05, -0.80],  # 2
    [-0.90,  0.95, -0.90],  # 3
    [-0.85, -0.90,  0.95],  # 4
    [ 1.05, -0.80,  1.00],  # 5
    [ 1.25,  1.25,  1.25],  # 6 = v_apex (strictly farthest)
    [-0.85,  1.00,  1.00],  # 7
], dtype=float)

G_shift = np.array([-0.35, -0.30, -0.25])
V = raw_V - G_shift  # hypothetical centroid G = (0, 0, 0)

FACES = [
    [0, 3, 2, 1],  # bottom (z-)
    [4, 5, 6, 7],  # top    (z+)
    [0, 1, 5, 4],  # front  (y-)
    [2, 3, 7, 6],  # back   (y+)
    [0, 4, 7, 3],  # left   (x-)
    [1, 2, 6, 5],  # right  (x+)
]

EDGES = [
    (0, 1), (1, 2), (2, 3), (3, 0),
    (4, 5), (5, 6), (6, 7), (7, 4),
    (0, 4), (1, 5), (2, 6), (3, 7),
]

APEX = 6
TREE = [
    (0, 1),
    (1, 5),
    (4, 5),
    (5, 6),
    (3, 7),
    (7, 6),
    (2, 6),
]

norms = np.linalg.norm(V, axis=1)
for k, q in TREE:
    assert norms[q] > norms[k], f"Edge {k}->{q} fails norm increase"
assert APEX == int(np.argmax(norms))

# Orthographic camera from front-right-top
azim = np.deg2rad(-54)
elev = np.deg2rad(24)
d_cam = np.array([np.cos(elev) * np.cos(azim), np.cos(elev) * np.sin(azim), np.sin(elev)])
r_cam = np.array([-np.sin(azim), np.cos(azim), 0.0])
u_cam = np.cross(d_cam, r_cam)

def proj(pts):
    pts = np.atleast_2d(pts)
    return np.column_stack([pts @ r_cam, pts @ u_cam]), pts @ d_cam

P2, Zv = proj(V)
G2, _ = proj(np.zeros((1, 3)))
G2 = G2[0]

# Center 2D projection horizontally so polyhedron sits cleanly in the middle of panels (a)-(b)
cx = 0.5 * (P2[:, 0].min() + P2[:, 0].max())
cy = 0.5 * (P2[:, 1].min() + P2[:, 1].max())
P2 = P2 - np.array([cx, cy])
G2 = G2 - np.array([cx, cy])

face_front = []
for f in FACES:
    a, b, c = V[f[0]], V[f[1]], V[f[2]]
    n = np.cross(b - a, c - a)
    if np.dot(n, a) < 0:
        n = -n
    face_front.append(np.dot(n, d_cam) > 0)

def edge_is_visible(i, j):
    return any(i in f and j in f and vis for f, vis in zip(FACES, face_front))

# ---------------------------------------------------------------------------
# Figure layout: 3 balanced panels with aligned bottom equations
# ---------------------------------------------------------------------------
fig, axes = plt.subplots(1, 3, figsize=(9.6, 3.45), gridspec_kw={"width_ratios": [1.05, 1.05, 1.0]})
plt.subplots_adjust(left=0.01, right=0.99, top=0.89, bottom=0.04, wspace=0.12)

COL_TREE = "#1d4ed8"
COL_APEX = "#d97706"
COL_G = "#b91c1c"
COL_TET = "#0f766e"
COL_EDGE = "#64748b"
COL_BACK = "#cbd5e1"

halo = [pe.withStroke(linewidth=2.3, foreground="white")]

XLIM_3D = (-2.05, 2.35)
YLIM_3D = (-2.25, 1.85)
Y_EQ_3D = -1.96

# ======================== PANEL (a): Spanning Tree =========================
ax = axes[0]
ax.set_aspect("equal")
ax.axis("off")
ax.set_title(r"(a) Ascent spanning tree (Lemma 1)", fontsize=9.1, fontweight="bold", pad=6)

for f, vis in zip(FACES, face_front):
    if vis:
        ax.add_patch(Polygon(P2[f], closed=True, facecolor="#f8fafc", edgecolor="none", alpha=0.55, zorder=1))

tree_set = set(TREE) | {(q, k) for (k, q) in TREE}

for i, j in EDGES:
    if (i, j) in tree_set:
        continue
    vis = edge_is_visible(i, j)
    ax.plot(
        [P2[i, 0], P2[j, 0]], [P2[i, 1], P2[j, 1]],
        color=COL_EDGE if vis else COL_BACK,
        lw=0.85 if vis else 0.75,
        ls="-" if vis else "--",
        zorder=2 if vis else 1,
    )

# Centroid G = 0 and dotted radial segments to v_k (1) and v_{p(k)} (5)
ax.scatter([G2[0]], [G2[1]], s=34, color=COL_G, zorder=6, edgecolors="white", linewidths=0.7)
ax.text(G2[0] - 0.10, G2[1] - 0.22, r"$G = 0$", color=COL_G, fontsize=8.4,
        ha="center", va="top", path_effects=halo, zorder=8)

for idx_r in (1, 5):
    ax.plot([G2[0], P2[idx_r, 0]], [G2[1], P2[idx_r, 1]],
            color=COL_G, lw=0.7, ls=":", alpha=0.55, zorder=2)

# Directed spanning-tree edges
for k, q in TREE:
    vis = edge_is_visible(k, q)
    arr = FancyArrowPatch(
        P2[k], P2[q],
        arrowstyle="-|>,head_length=5.2,head_width=3.0",
        color=COL_TREE,
        lw=1.7 if vis else 1.2,
        linestyle="-" if vis else (0, (4, 2.2)),
        alpha=0.95 if vis else 0.65,
        shrinkA=4.5, shrinkB=7.5 if q == APEX else 5.0,
        zorder=5 if vis else 3,
    )
    ax.add_patch(arr)

# Vertices
for i in range(len(V)):
    if i == APEX:
        ax.scatter([P2[i, 0]], [P2[i, 1]], s=95, marker="*", color=COL_APEX,
                   edgecolors="#78350f", linewidths=0.6, zorder=9)
    else:
        vis = any(i in f and v for f, v in zip(FACES, face_front))
        ax.scatter([P2[i, 0]], [P2[i, 1]], s=22, color="#1e293b" if vis else "#94a3b8",
                   edgecolors="white", linewidths=0.6, zorder=7)

ax.text(P2[APEX, 0] + 0.08, P2[APEX, 1] + 0.14, r"$v_{\mathrm{apex}}$", color="#92400e",
        fontsize=9.0, fontweight="bold", ha="left", va="bottom", path_effects=halo, zorder=10)
ax.text(P2[1, 0] + 0.10, P2[1, 1] - 0.10, r"$v_k$", color="#0f172a",
        fontsize=8.5, ha="left", va="top", path_effects=halo, zorder=10)
ax.text(P2[5, 0] + 0.14, P2[5, 1] - 0.03, r"$v_{p(k)}$", color=COL_TREE,
        fontsize=8.5, ha="left", va="center", path_effects=halo, zorder=10)

ax.text(0.15, Y_EQ_3D, r"$(v_{p(k)} - v_k)\!\cdot\! v_k \geq 0 \;\Rightarrow\; \|v_{p(k)}\| > \|v_k\|$",
        fontsize=7.9, color="#1e3a8a", ha="center", va="center")

ax.set_xlim(*XLIM_3D)
ax.set_ylim(*YLIM_3D)


# ======================== PANEL (b): Vertex-Coning =========================
ax = axes[1]
ax.set_aspect("equal")
ax.axis("off")
ax.set_title("(b) Vertex-coning from $u = v_{\\mathrm{apex}}$ (§2.2)", fontsize=9.1, fontweight="bold", pad=6)

T_rep = (APEX, 0, 1, 5)
tet_faces = [
    [APEX, 0, 1],
    [APEX, 1, 5],
    [APEX, 5, 0],
    [0, 1, 5],
]

for f, vis in zip(FACES, face_front):
    if vis:
        ax.add_patch(Polygon(P2[f], closed=True, facecolor="#f8fafc", edgecolor="none", alpha=0.45, zorder=1))

for tf in tet_faces:
    ax.add_patch(Polygon(P2[tf], closed=True, facecolor=COL_TET, edgecolor="none", alpha=0.17, zorder=3))

for i, j in EDGES:
    vis = edge_is_visible(i, j)
    ax.plot(
        [P2[i, 0], P2[j, 0]], [P2[i, 1], P2[j, 1]],
        color=COL_EDGE if vis else COL_BACK,
        lw=0.85 if vis else 0.7,
        ls="-" if vis else "--",
        zorder=2,
    )

# Face triangulation diagonals on opposite faces
for i, j in [(0, 2), (0, 5), (0, 7)]:
    ax.plot([P2[i, 0], P2[j, 0]], [P2[i, 1], P2[j, 1]],
            color="#64748b", lw=0.8, ls=":", alpha=0.85, zorder=3)

# Coning rays from u = apex to opposite vertices
for v_opp in (0, 1, 3, 4):
    is_rep = v_opp in (0, 1)
    ax.plot([P2[APEX, 0], P2[v_opp, 0]], [P2[APEX, 1], P2[v_opp, 1]],
            color=COL_TET if is_rep else "#94a3b8",
            lw=1.35 if is_rep else 0.75,
            ls="-" if is_rep else "-.",
            alpha=0.95 if is_rep else 0.65,
            zorder=4 if is_rep else 2)

for i, j in [(0, 1), (1, 5), (0, 5), (APEX, 5)]:
    ax.plot([P2[i, 0], P2[j, 0]], [P2[i, 1], P2[j, 1]],
            color=COL_TET, lw=1.45, zorder=5)

c_tet = V[list(T_rep)].mean(axis=0)
c_tet2, _ = proj(c_tet[None, :])
c_tet2 = c_tet2[0] - np.array([cx, cy])
ax.scatter([c_tet2[0]], [c_tet2[1]], s=28, color=COL_TET, edgecolors="white", linewidths=0.7, zorder=8)
ax.text(c_tet2[0] + 0.13, c_tet2[1] - 0.13, r"$c(T_t)$", color="#115e59",
        fontsize=8.3, ha="left", va="top", path_effects=halo, zorder=10)

ax.scatter([G2[0]], [G2[1]], s=30, color=COL_G, zorder=8, edgecolors="white", linewidths=0.7)
ax.text(G2[0] - 0.18, G2[1] + 0.12, r"$G$", color=COL_G, fontsize=8.3,
        ha="right", va="bottom", path_effects=halo, zorder=10)

for i in range(len(V)):
    if i == APEX:
        ax.scatter([P2[i, 0]], [P2[i, 1]], s=95, marker="*", color=COL_APEX,
                   edgecolors="#78350f", linewidths=0.6, zorder=9)
    else:
        in_rep = i in T_rep
        ax.scatter([P2[i, 0]], [P2[i, 1]], s=24 if in_rep else 18,
                   color=COL_TET if in_rep else "#64748b",
                   edgecolors="white", linewidths=0.6, zorder=7)

ax.text(P2[APEX, 0] + 0.06, P2[APEX, 1] + 0.14, r"$u = v_{\mathrm{apex}}$", color="#92400e",
        fontsize=8.6, fontweight="bold", ha="center", va="bottom", path_effects=halo, zorder=10)
ax.text(P2[1, 0] - 0.35, P2[1, 1] + 0.36, r"$T_t$", color="#115e59", fontsize=9.0, fontweight="bold",
        path_effects=halo, zorder=9)

ax.text(0.15, Y_EQ_3D, r"$G = \sum_{t=1}^{m}\lambda_t c(T_t) = 0,\;\; w_u(\lambda)\equiv 1/4$",
        fontsize=7.9, color="#115e59", ha="center", va="center")

ax.set_xlim(*XLIM_3D)
ax.set_ylim(*YLIM_3D)


# ======================== PANEL (c): Simplex Bisection =====================
ax = axes[2]
ax.set_aspect("equal")
ax.axis("off")
ax.set_title(r"(c) Adaptive bisection of $\Delta_{m-1}$ (Prop. 1)", fontsize=9.1, fontweight="bold", pad=6)

root_tri = np.array([
    [-1.25, -0.82],
    [ 1.25, -0.82],
    [ 0.00,  1.345],
])

hard_pt = np.array([0.42, -0.35])

def longest_edge_split(tri):
    lens = [
        np.linalg.norm(tri[1] - tri[0]),
        np.linalg.norm(tri[2] - tri[1]),
        np.linalg.norm(tri[0] - tri[2]),
    ]
    e = int(np.argmax(lens))
    a, b, c = tri[e], tri[(e + 1) % 3], tri[(e + 2) % 3]
    mid = 0.5 * (a + b)
    return np.array([a, mid, c]), np.array([mid, b, c])

def dist_to_hard(tri):
    return np.linalg.norm(tri.mean(axis=0) - hard_pt)

leaves = []
def refine(tri, depth):
    d = dist_to_hard(tri)
    diam = max(
        np.linalg.norm(tri[1] - tri[0]),
        np.linalg.norm(tri[2] - tri[1]),
        np.linalg.norm(tri[0] - tri[2]),
    )
    if depth >= 6 or (depth >= 2 and d > 0.55 * diam):
        leaves.append((tri, depth, d))
        return
    t1, t2 = longest_edge_split(tri)
    refine(t1, depth + 1)
    refine(t2, depth + 1)

refine(root_tri, 0)

cmap = plt.cm.YlGn
for tri, depth, d in leaves:
    val = np.clip(0.18 + 0.42 * (d / 1.55), 0.16, 0.68)
    ax.add_patch(Polygon(tri, closed=True, facecolor=cmap(val), edgecolor="#0f766e",
                         linewidth=0.55, alpha=0.85, zorder=2))

best_leaf = min(leaves, key=lambda item: np.linalg.norm(item[0].mean(axis=0) - np.array([-0.25, 0.48])))[0]
ax.add_patch(Polygon(best_leaf, closed=True, facecolor="#dbeafe", edgecolor=COL_TREE,
                     linewidth=1.45, alpha=0.9, zorder=4))
ax.scatter(best_leaf[:, 0], best_leaf[:, 1], s=18, color=COL_TREE, edgecolors="white", linewidths=0.5, zorder=6)
bl_cen = best_leaf.mean(axis=0)
ax.text(bl_cen[0] - 0.02, bl_cen[1] - 0.02, r"$S_j$", color="#1e3a8a", fontsize=8.4,
        fontweight="bold", ha="center", va="center", zorder=7)

ax.add_patch(Polygon(root_tri, closed=True, facecolor="none", edgecolor="#0f172a", linewidth=1.15, zorder=5))

ax.text(root_tri[0, 0] - 0.04, root_tri[0, 1] - 0.12, r"$e_1$", fontsize=8.2, ha="center", va="top")
ax.text(root_tri[1, 0] + 0.04, root_tri[1, 1] - 0.12, r"$e_2$", fontsize=8.2, ha="center", va="top")
ax.text(root_tri[2, 0], root_tri[2, 1] + 0.08, r"$e_3$", fontsize=8.2, ha="center", va="bottom")

# Point cleanly to the interior vertical edge / right corner of S_j (not crowding e_3)
target_corner = best_leaf[np.argmin(np.abs(best_leaf[:, 0]) + np.abs(best_leaf[:, 1] - 0.26))]
ax.annotate(
    r"$Y(w^{(r)}) \succeq \varepsilon I$",
    xy=(target_corner[0] + 0.03, target_corner[1] + 0.04),
    xytext=(0.95, 0.96),
    fontsize=7.9, color="#1e3a8a",
    ha="center", va="center",
    arrowprops=dict(arrowstyle="->", color=COL_TREE, lw=0.85, connectionstyle="arc3,rad=0.16"),
    path_effects=halo,
    zorder=9,
)

ax.annotate(
    "finer splits\nnear spiral",
    xy=(hard_pt[0] + 0.06, hard_pt[1] + 0.03),
    xytext=(1.10, 0.30),
    fontsize=7.0, color="#334155",
    ha="center", va="center",
    arrowprops=dict(arrowstyle="->", color="#475569", lw=0.75, connectionstyle="arc3,rad=-0.16"),
    zorder=9,
)

# Align bottom caption to exact same vertical fraction as Y_EQ_3D in (a)-(b)
# Fraction from bottom in (a)-(b): (-1.96 - (-2.25)) / (1.85 - (-2.25)) = 0.29 / 4.10 = 0.0707
# For panel (c) ylim (-1.58, 1.65) -> height 3.23 -> y_eq = -1.58 + 0.0707 * 3.23 = -1.35
ax.text(0.05, -1.35, r"Exact $\mathbb{Q}$ $LDL^T$ at all corners $\Rightarrow$ no $M \succeq 0$, $M \neq 0$",
        fontsize=7.9, color="#14532d", ha="center", va="center")

ax.set_xlim(-1.55, 1.72)
ax.set_ylim(-1.58, 1.65)

out_pdf = "/Users/robert/projects/openmathproblems/mm/pub_lower_bounds/fig_reduction.pdf"
out_png = "/Users/robert/projects/openmathproblems/mm/pub_lower_bounds/fig_reduction.png"
fig.savefig(out_pdf, bbox_inches="tight", pad_inches=0.04)
fig.savefig(out_png, dpi=240, bbox_inches="tight", pad_inches=0.04)
print(f"Saved {out_pdf} and {out_png} ({len(leaves)} simplex leaves)")
