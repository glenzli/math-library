# #h-99b20a934b2d1d25 实区间的尺度费用与正分隔

引理 #h-1618f6c95e333021（覆盖闭区间的直径下界）：设 $a,b\in\mathbb R$ 且 $a\le b$。若有限或可数个非空有界集合 $U_i\subset\mathbb R$ 覆盖 $[a,b]$，则
$$
b-a\le \sum_i\operatorname{diam}U_i.
$$

**证明。** 只需考虑 $a<b$ 且右端有限的情形。记 $\alpha_i=\inf U_i$、$\beta_i=\sup U_i$。任意两点的距离不超过 $\beta_i-\alpha_i$，而 $U_i$ 中的点可以分别任意接近 $\alpha_i$ 和 $\beta_i$，所以 $\operatorname{diam}U_i=\beta_i-\alpha_i$。给定 $\varepsilon>0$，用开区间
$$
J_i=(\alpha_i-\varepsilon 2^{-i-1},\ \beta_i+\varepsilon 2^{-i-1})
$$
包住 $U_i$。$J_i$ 的长度为 $\operatorname{diam}U_i+\varepsilon 2^{-i}$。由上面所述的 Heine–Borel 定理，可从这些 $J_i$ 中取出有限个，仍盖住 $[a,b]$。

怎样用这个有限覆盖估计长度？从 $x_0=a$ 出发。只要 $x_k<b$，就在有限子覆盖中选一个包含 $x_k$ 的开区间，把它的右端点记为 $x_{k+1}$。因为包含的是内点，$x_{k+1}>x_k$，所以每一步选到的都不是先前用过的区间。有限步后必有 $x_N\ge b$；否则当前点仍在 $[a,b]$ 中，还能选到一个新的区间。每一步走过的距离不超过所选区间的长度，于是
$$
b-a\le x_N-a\le
\sum_i\bigl(\operatorname{diam}U_i+\varepsilon 2^{-i}\bigr)
\le\sum_i\operatorname{diam}U_i+\varepsilon.
$$
令 $\varepsilon\downarrow0$，便得到下界。

命题 #h-ffa77df821c43b9f（区间的一维外测度）：设 $I\subset\mathbb R$ 是区间，即只要含有两点，就含有两点之间的全部实数。允许 $I$ 为空集、单点或无界区间。记 $\ell(I)$ 为其长度：有界非空时为 $\sup I-\inf I$，空集时为 $0$，无界时为 $+\infty$。那么对每个 $\delta>0$，
$$
\mathcal H_\delta^1(I)=\mathcal H^1(I)=\ell(I).
$$

**证明。** 固定 $\delta>0$。空集用空族覆盖，单点用自身覆盖，费用都是 $0$。若 $I$ 有界且含有两个不同的点，记 $a=\inf I$、$b=\sup I$、$L=b-a>0$。取正整数 $m$ 使 $L/m\le\delta$，把 $[a,b]$ 等分为 $m$ 个闭段。这些闭段盖住 $I$，总费用为 $m(L/m)=L$，所以 $\mathcal H_\delta^1(I)\le L$。

反过来，$(a,b)\subset I$：每个介于 $a$ 和 $b$ 之间的点，左右各有 $I$ 中的点。于是对任意 $0<\eta<L/2$，覆盖 $I$ 的盖片也盖住 $[a+\eta,b-\eta]$。所有盖片非空且直径有限，引理 1.6 给出总费用至少为 $L-2\eta$。由于 $\eta$ 可任意小，每个覆盖的费用都至少为 $L$，取下确界即得等式。

若 $I$ 无界，则任给 $R>0$，可在 $I$ 中取到相距至少 $R$ 的两点，它们之间的闭区间也在 $I$ 中。由有界情形和命题 1.3 的单调性，$\mathcal H_\delta^1(I)\ge R$。故无界情形的值为 $+\infty$。最后按定义 1.2 取尺度极限，得到 $\mathcal H^1(I)=\ell(I)$。
