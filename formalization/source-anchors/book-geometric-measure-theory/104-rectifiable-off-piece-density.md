# #h-1ce452554dd71319 块外的长度沿块几乎处处可忽略

下面用一个小球选取事实：对中心位于有界集且半径有统一上界的一族欧氏开球，可选出至多可数个互不相交的球 $B_j$，使原球族的并含在 $\bigcup_j5B_j$ 中，$5B_j$ 表示同中心、五倍半径。证明是逐次选择半径大于剩余半径上确界一半的球，并去掉和它相交的球。每个被去掉的球半径至多为所选球两倍，故整个球含在五倍球中。只要选取无限继续，所选半径必趋零，因为这些球都位于某个有界区域且互不相交；若还有一个正半径的球永远不被处理，以后的选取半径都至少是它的一半，矛盾。

引理 #h-eefd5bbe09f54753（块外的长度沿块几乎处处可忽略）：设 $G$ 是一份有界参数域的双 Lipschitz 像，$\nu$ 是局部有限 Borel 测度，且 $\nu(G)=0$。假设 $G$ 及其参数域是 Borel 的。则对 $\mathcal H^1$ 几乎每个 $x\in G$，
$$
\lim_{r\downarrow0}\frac{\nu(B(x,r))}{r}=0.
\tag{11.4}
$$

**证明。** 设双 Lipschitz 下、上界分别为 $m,M>0$。$G$ 可以由可数个紧子集覆盖到只差一个 $\mathcal H^1$ 零测集：在有界的 Borel 参数集内用 Lebesgue 内正则性取紧近似，再送到 $G$，未覆盖部分因 Lipschitz 仍为零测。故只需固定紧集 $K\subset G$。令 $D$ 是 $K$ 中使 $\limsup_{r\downarrow0}\nu(B(x,r))/r>\eta$ 的点，其中 $\eta>0$ 固定。若 $\delta>0$，对每个 $x\in D$ 可取中心为 $x$、半径 $\rho<\delta$ 的小球，满足 $\nu(B(x,\rho))>\eta\rho$。按上面的小球选取法，取相互不交的 $B_j=B(x_j,\rho_j)$，其五倍球覆盖 $D$。

在 $G\cap 5B_j$ 内任意两像点间的距离至多 $10\rho_j$，逆映射下的参数集因而直径至多 $10\rho_j/m$。该参数集可装进同长度的实区间，命题 3.2 给 $\mathcal H^1(G\cap5B_j)\le 10M\rho_j/m$。写 $K_\delta=\{y:\operatorname{dist}(y,K)<\delta\}$，便有
$$
\mathcal H^1(D)
\le \frac{10M}{m}\sum_j\rho_j
\le \frac{10M}{m\eta}\sum_j\nu(B_j)
\le \frac{10M}{m\eta}\nu(K_\delta).
$$
各小球不交且都在 $K_\delta$。当 $\delta\downarrow0$，最后一项趋向 $\nu(K)=0$（$K$ 闭且邻域的测度局部有限）。所以 $D$ 为零测；取 $\eta$ 依次为 $1,1/2,\ldots$ 即得 (11.4)。即便坏点集合的可测性未先检查，上述估计也直接说明其外测度为零。
