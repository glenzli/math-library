# #h-baf63e10577b59c5 有限代表点推前的平坦范数误差

命题 #h-bd740140fe441f12（有限代表点的平坦范数误差）：令 $T=\mu-\nu$，其中 $\mu,\nu$ 是共同紧集 $K\subseteq\mathbb R^d$ 上的有限正 Radon 测度，记 $A=\mu(K),B=\nu(K)$，尺度 $\lambda>0$。对每个 $\varepsilon>0$ 取下面的有限 Borel 分割，并令 $\mu_\varepsilon,\nu_\varepsilon$ 为同一个代表点映射的实际推前。

下面将最小值与 $\mathcal F_\lambda$ 对齐。用有限个直径至多 $\varepsilon$ 的 Borel 单元分割 $K$，每个非空单元选一个代表点，将该单元中的质量送到这个点，得到 $\mu_\varepsilon,\nu_\varepsilon$ 与 $T_\varepsilon=\mu_\varepsilon-\nu_\varepsilon$。任一正测度 $\mu$ 向代表点的移动，可把每个 $x$ 到其代表 $p(x)$ 的线段以 $\mu$ 加权，得到质量至多 $\varepsilon A$、边界为 $\mu_\varepsilon-\mu$ 的正规一维流。具体地，对紧支光滑一形式 $\alpha$，在每条线段上积分它再取 $\mu$ 积分；质量界使这个泛函是流，端点公式给边界且它是有限测度。支集包含在 $K$ 的闭凸包里，因而紧。对 $\nu$ 也这样做，两者相减便有
$$
\bigl|\mathcal F_\lambda(T)-\mathcal F_\lambda(T_\varepsilon)\bigr|
\le\mathcal F_\lambda(T-T_\varepsilon)\le\lambda\varepsilon(A+B).
\tag{35.3}
$$
