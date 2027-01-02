# 第十三章　紧自伴算子的谱与 Galerkin 逼近

实对称矩阵的特征向量可以由二次型在单位球面上的极值刻画。但无限维空间的单位球面并不紧，极值序列一般不能保证具有范数收敛子列；即使存在弱收敛子列，所得弱极限也未必仍在单位球面上。

在紧自伴算子的情形，紧性使弱收敛子列的像依范数收敛，自伴性则用于由二次型极值构造特征向量。本章在此基础上证明紧自伴谱分解，并研究有限维 Galerkin 压缩对原算子谱的逼近。

## 13.1 为什么模最大的二次型读数能给出特征向量

设 $H$ 是实或复 Hilbert 空间，内积对第一变量线性、对第二变量共轭线性。沿用[第二章](02_bounded_linear_operators.md)的算子范数。

**定义 13.1（自伴算子与二次型）。** 对 $T\in\mathcal B(H,H)$，若对所有 $x,y\in H$ 都有
$$
\langle Tx,y\rangle=\langle x,Ty\rangle,
$$
称 $T$ 为**自伴算子**。记 $q_T(x)=\langle Tx,x\rangle$。由自伴性及内积的共轭对称性，$q_T(x)=\overline{q_T(x)}$，故二次型取实值。若 $x\ne0$ 且 $Tx=\lambda x$，称 $\lambda$ 为特征值，$x$ 为对应的特征向量；此时 $\lambda=q_T(x)/\|x\|^2$ 为实数。

**命题 13.2（二次型测得算子范数）。** 若 $H\ne\{0\}$，$T$ 有界自伴，则
$$
\|T\|=\sup_{\|x\|=1}|q_T(x)|.
\tag{13.1}
$$

**证明。** 记右端为 $M$。由 Cauchy–Schwarz 不等式，$|q_T(x)|\le\|T\|\|x\|^2$，故 $M\le\|T\|$；再由齐次性，$|q_T(z)|\le M\|z\|^2$ 对所有 $z$ 成立。任取单位向量 $x,y$。将 $y$ 乘以适当的模为 $1$ 的标量，得到 $y'$ 使 $\langle Tx,y'\rangle=|\langle Tx,y\rangle|$：非零内积时，复情形取其单位相位，实情形取其符号；零内积时取 $y'=y$。由自伴性，
$$
4|\langle Tx,y\rangle|
=q_T(x+y')-q_T(x-y')
\le M\bigl(\|x+y'\|^2+\|x-y'\|^2\bigr)
=4M .
$$
最后一步是平行四边形恒等式。若 $Tx\ne0$，可取 $y=Tx/\|Tx\|$，得 $\|Tx\|\le M$；若 $Tx=0$，同一不等式直接成立。对所有单位向量取上确界，得 $\|T\|\le M$。

**引理 13.3（存在模最大的特征值）。** 若 $T$ 是非零紧自伴算子，则存在单位向量 $u$ 和实数 $\lambda$，使 $Tu=\lambda u$ 且 $|\lambda|=\|T\|$。

**证明。** 由 (13.1)，选单位向量列 $(u_n)$ 使 $|q_T(u_n)|\to\|T\|$。由[第十章定理 10.6](10_weak_convergence_and_hilbert_subsequences.md)，有子列 $u_{n_k}\rightharpoonup u$，$\|u\|\le1$。紧性和[第十二章定理 12.8](12_compact_operators_and_finite_rank_approximation.md)给出 $Tu_{n_k}\to Tu$ 按范数成立。现在
$$
|q_T(u_{n_k})-q_T(u)|
\le\|(T u_{n_k}-Tu)\|\,\|u_{n_k}\|+|\langle Tu,u_{n_k}-u\rangle|
\longrightarrow0;
$$
第二项由弱收敛及共轭对称性趋于零，其中 $Tu$ 为固定向量。于是 $|q_T(u)|=\|T\|$。结合 $|q_T(u)|\le \|T\|\|u\|^2$ 与 $\|T\|>0$，得 $\|u\|=1$。此处由等式与范数估计证明极限属于单位球面，并未假设单位球面是弱序列闭集。

令 $\lambda=q_T(u)$。它是实数，且 $|\lambda|=\|T\|$。展开距离，
$$
\|Tu-\lambda u\|^2=\|Tu\|^2-2\lambda q_T(u)+\lambda^2
=\|Tu\|^2-\lambda^2\le0.
$$
故 $Tu=\lambda u$。所得特征值可以为负；若仅取二次型的上确界而不取绝对值，就不能保证得到模最大的特征值。

## 13.2 取走特征方向后还剩什么

**定理 13.4（紧自伴谱分解）。** 设 $T:H\to H$ 是实或复 Hilbert 空间上的紧自伴算子，不要求 $H$ 可分。存在有限或可数无限的正交归一向量列 $(u_j)$ 及对应的非零实特征值 $(\lambda_j)$，使 $|\lambda_1|\ge|\lambda_2|\ge\cdots$，且
$$
H=\ker T\oplus\overline{\operatorname{span}}\{u_j\},\qquad
Tx=\sum_j\lambda_j\langle x,u_j\rangle u_j .
\tag{13.2}
$$
若该列无限，则 $\lambda_j\to0$。所有非零特征值都在表中，其重数有限且等于在表中的重复次数。写 $S_Nx=\sum_{j\le N}\lambda_j\langle x,u_j\rangle u_j$，则
$$
\|T-S_N\|=|\lambda_{N+1}|,
\tag{13.3}
$$
当已取完所有项时右端约定为 $0$。$T=0$ 时取空列。

**证明。** 起初令 $M_0=H$，若 $T\ne0$，由引理 13.3 选 $u_1$。已选 $u_1,\ldots,u_n$ 后，令 $M_n=\{u_1,\ldots,u_n\}^\perp$。对任意 $x\in M_n$，由自伴性，
$$
\langle Tx,u_j\rangle=\langle x,Tu_j\rangle
=\lambda_j\langle x,u_j\rangle=0\qquad (j\le n).
$$
所以 $T$ 保持闭子空间 $M_n$。限制在 $M_n$ 上仍自伴且紧：从 $M_n$ 的有界序列抽得的输出极限因 $M_n$ 闭合而留在其中。若 $T|_{M_n}=0$，则停止；否则用引理 13.3 在 $M_n$ 选出 $u_{n+1}$，使 $|\lambda_{n+1}|=\|T|_{M_n}\|$。由于 $M_n\subseteq M_{n-1}$，这些模长不增。

若得到无限列而有无限多个 $j$ 满足 $|\lambda_j|\ge\varepsilon>0$，则对应的 $Tu_j$ 两两正交，且范数至少为 $\varepsilon$，任意不同两项距离至少为 $\sqrt2\,\varepsilon$。这与紧算子把有界序列送到有范数收敛子列的序列相矛盾。因此在无限情形中 $|\lambda_j|\to0$。

记 $P_N$ 为到 $\operatorname{span}\{u_j:j\le N\}$ 的正交投影。正交坐标公式给出 $S_N=TP_N$，且 $(I-P_N)x\in M_N$，$\|(I-P_N)x\|\le\|x\|$。故
$$
\|(T-S_N)x\|=\|T(I-P_N)x\|\le \|T|_{M_N}\|\|x\|.
$$
若还有下一项，代入 $x=u_{N+1}$ 就达到上界；若已停止，限制算子为零。故得 (13.3)，从而有限和等于 $Tx$ 或按算子范数收敛到 $T$。

令 $E=\overline{\operatorname{span}}\{u_j\}$。对 $x\in E^\perp$，每个 $S_Nx=0$，由 (13.3) 得 $Tx=0$。反过来，若 $Tx=0$，自伴性使 $0=\langle Tx,u_j\rangle=\lambda_j\langle x,u_j\rangle$；由于 $\lambda_j\ne0$，所以 $x\in E^\perp$。这给出 $E^\perp=\ker T$，并由正交分解得到 (13.2)。

若 $Tx=\lambda x$ 且 $\lambda\ne0$，从 $Tx\in E$ 得 $x\in E$。对每个 $u_j$ 取内积，又得 $(\lambda-\lambda_j)\langle x,u_j\rangle=0$。所以 $x$ 只能位于表中 $\lambda_j=\lambda$ 的那些方向上，否则 $x$ 与 $E$ 正交，只能为零。因为无限表的模长趋于零，非零 $\lambda$ 在表中出现有限次；这些向量恰好张成它的整个特征空间。

**定义 13.5（谱）。** 对复 Hilbert 空间上的有界算子 $T$，记 $\sigma(T)$ 为使 $T-zI$ 没有处处定义的有界线性逆的复数 $z$ 的集合。这里 $I$ 为恒等算子。谱不同于特征值的集合：算子可能单射，却不能在全空间上有界地求逆。

**推论 13.6（非零谱与零的区别）。** 对复 Hilbert 空间上的紧自伴算子，$\sigma(T)\setminus\{0\}$ 恰由定理 13.4 的非零特征值组成。若 $H$ 无限维，则 $0\in\sigma(T)$，但 $0$ 是特征值当且仅当 $\ker T\ne\{0\}$。若 $H$ 有限维，则 $0\in\sigma(T)$ 当且仅当 $\ker T\ne\{0\}$。

**证明。** 非零特征值使 $T-zI$ 有非零核，必为谱点。若 $z\ne0$ 且不在特征值表中，有限表不含与 $z$ 重合的项；在无限表中，一旦 $|\lambda_j|<|z|/2$，便有 $|\lambda_j-z|\ge |z|/2$。所以 $|z|$ 和各 $|\lambda_j-z|$ 有共同的正下界 $\delta$（空表时只取 $|z|$）。记 $P_0$ 为到 $\ker T$ 的投影，逐方向定义
$$
R_z x=-z^{-1}P_0x+\sum_j(\lambda_j-z)^{-1}\langle x,u_j\rangle u_j .
$$
由有限正交投影的勾股式，$\sum_j|\langle x,u_j\rangle|^2\le\|x-P_0x\|^2$，所以级数为范数 Cauchy，且 $\|R_zx\|\le\delta^{-1}\|x\|$。在核与各 $u_j$ 上逐项验证，$R_z$ 的确在两侧逆转 $T-zI$；由线性、连续性及 (13.2) 给出的稠密张成，这在全空间成立。

若 $H$ 无限维且特征列有限，则核非零。若特征列无限，$\|Tu_j\|=|\lambda_j|\to0$ 而 $\|u_j\|=1$，这与存在有界逆所要求的统一下界矛盾。故两种情况下 $0$ 都是谱点。是否为特征值只需检查核。有限维中，线性算子可逆等价于核为零，而且逆自动有界，这也包括零空间（其谱为空）。

## 13.3 有限矩阵逼近的是哪一个谱

设 $H_n$ 为 $H$ 中有限维线性子空间，$P_n$ 为到 $H_n$ 的正交投影。给定算子 $T$，将特征方程限制到 $H_n$ 中测试：对 $x_n\in H_n\setminus\{0\}$，要求
$$
\langle Tx_n,v\rangle=\mu_n\langle x_n,v\rangle\quad(v\in H_n).
$$
该方程等价于 $A_n x_n=\mu_n x_n$，其中 $A_n=P_n T|_{H_n}:H_n\to H_n$，称 $A_n$ 为**Galerkin 压缩**。另记 $\widetilde A_n=P_nTP_n:H\to H$，即将 $A_n$ 零延拓到 $H_n^\perp$ 上。有限矩阵的特征值是 $A_n$ 的特征值。对复空间，$\widetilde A_n-zI$ 在 $H_n\oplus H_n^\perp$ 上分块为 $A_n-zI$ 与 $-zI$；当 $H_n^\perp\ne\{0\}$ 时，$\sigma(\widetilde A_n)=\sigma(A_n)\cup\{0\}$。由零延拓引入的零谱点不一定是原有限矩阵的特征值；矩阵本身也可能已有零特征值。

**定理 13.7（压缩的范数误差）。** 设 $T$ 紧自伴，且 $\|P_nx-x\|\to0$ 对所有 $x\in H$ 成立。则
$$
\delta_n:=\|T-\widetilde A_n\|\le 2\|(I-P_n)T\|\longrightarrow0 .
\tag{13.4}
$$

**证明。** 由 $T$ 的紧性，对任意 $\varepsilon>0$，可为 $T(B_H)$ 选取有限 $\varepsilon$ 网（命题 12.3），网点记为 $y_i$。正交投影满足 $\|I-P_n\|\le1$。对每个 $Tx$（$\|x\|\le1$），选取一个与其距离小于 $\varepsilon$ 的网点，得到
$$
\|(I-P_n)Tx\|\le\varepsilon+\max_i\|(I-P_n)y_i\|.
$$
由于网点有限，右端第二项随 $n$ 趋于无穷而趋于零。由 $\varepsilon$ 的任意性，得 $\|(I-P_n)T\|\to0$。

由 $T$ 与 $P_n$ 的自伴性，
$$
\langle T(I-P_n)x,y\rangle=\langle x,(I-P_n)Ty\rangle .
$$
在 $x,y$ 的闭单位球上取绝对值的上确界（用 Cauchy–Schwarz 并选与测试向量平行的单位向量取到范数），得到 $\|T(I-P_n)\|=\|(I-P_n)T\|$。现在写 $T-P_nTP_n=(I-P_n)T+P_nT(I-P_n)$，用 $\|P_n\|\le1$ 即得 (13.4)。

**命题 13.8（非零谱的双向验证）。** 在定理 13.7 的条件下：

1. 给定 $T$ 的非零特征值 $\lambda$ 和相应的单位特征向量 $u$。当 $\|P_nu\|>0$ 时，$A_n$ 至少有一个特征值 $\mu_n$ 满足 $|\mu_n-\lambda|\le\delta_n/\|P_nu\|$。特别地，可从实际有限矩阵的特征值选出趋于 $\lambda$ 的列，并且最终 $\mu_n\ne0$。
2. 若 $n_k$ 严格递增，$\mu_{n_k}$ 是 $A_{n_k}$ 的特征值且 $\mu_{n_k}\to\lambda\ne0$，则 $\lambda$ 是 $T$ 的特征值。任一列相应的单位特征向量在 $H$ 中都可抽出范数收敛子列，其极限属于 $\lambda$ 的特征空间。

**证明。** 对第一项，利用 $P_n\widetilde A_n=\widetilde A_n$ 及 $\widetilde A_n P_n=\widetilde A_n$，有
$$
\|(A_n-\lambda I)P_nu\|
=\|P_n(\widetilde A_n-T)u\|\le\delta_n .
$$
$A_n$ 在 $H_n$ 上自伴，有限维时使用定理 13.4 所得的特征向量及核的正交归一基，合成 $H_n$ 的一组基。在这组基中，对任意 $w\in H_n$，每个坐标都被 $A_n-\lambda I$ 乘以某个 $\mu-\lambda$，所以
$$
\|(A_n-\lambda I)w\|\ge\min_{\mu\text{ 为 }A_n\text{ 的特征值}}|\mu-\lambda|\,\|w\|.
$$
取 $w=P_nu$ 得误差界。由 $P_nu\to u$ 与 $\delta_n\to0$，该界趋于零。$|\lambda|>0$ 保证选到的有限矩阵特征值最终非零。

对第二项，取单位特征向量 $w_k\in H_{n_k}$，于是 $\widetilde A_{n_k}w_k=\mu_{n_k}w_k$，且 $\|Tw_k-\mu_{n_k}w_k\|\le\delta_{n_k}\to0$。由紧性，$(Tw_k)$ 有范数收敛子列，记其极限为 $y$。同一子列上由 $\mu_{n_k}\to\lambda\ne0$ 可知 $w_k\to w=y/\lambda$，并有 $\|w\|=1$。由 $T$ 连续和残差趋零可得 $Tw=\lambda w$。这个证明同样适用于任取的一列单位特征向量。

上述两个断言均针对非零谱点。若 $\lambda$ 为孤立的重特征值，只能确定范数收敛的向量子列的极限属于相应的特征空间，并不指定其中的特征方向。该特征空间可以有不同的正交归一基；上述误差估计也未给出有限矩阵在该谱点邻域内的精确谱重数。若矩阵特征值趋于零，则第二项证明中的分母可能趋于零，因而不能由此断言原算子有零特征向量。

## 13.4 连续厄米核怎样变成矩阵

在 $H=L^2([0,1],\mathbb F)$ 中，把几乎处处相等的函数视为同一元素，取 $\langle f,g\rangle=\int_0^1 f(t)\overline{g(t)}\,\mathrm dt$。这里用 Lebesgue 积分。积分 Cauchy–Schwarz 给出内积有限，并推出范数的三角不等式。完备性也可直接核对：从 $L^2$ Cauchy 列抽出 $g_k$，使 $\|g_{k+1}-g_k\|_2\le2^{-k}$。有限和 $\sum_{k=1}^N |g_{k+1}-g_k|$ 的 $L^2$ 范数至多为 $\sum_{k=1}^N 2^{-k}$；用单调收敛定理作用于这些有限和的平方，得到全和平方可积。因此 $g=g_1+\sum_{k\ge1}(g_{k+1}-g_k)$ 几乎处处有定义且在 $L^2$ 中。同理估计尾部得 $\|g-g_k\|_2\le\sum_{j\ge k}2^{-j}\to0$，原 Cauchy 列也收敛到 $g$。这里不把连续函数误当成一个完备的平方积分空间。

**命题 13.9（连续厄米核与网格压缩）。** 设 $K:[0,1]^2\to\mathbb F$ 连续，并满足 $K(t,s)=\overline{K(s,t)}$，称为厄米核（实情形为对称核）。令
$$
(Tf)(t)=\int_0^1 K(t,s)f(s)\,\mathrm ds .
$$
则 $T$ 在 $H$ 上紧自伴。将区间等分为 $m$ 段 $I_i$（端点归属不影响积分），令 $H_m$ 为在各段上取常值的函数空间，$\phi_i=\sqrt m\,\mathbf1_{I_i}$ 是其正交归一基。记到 $H_m$ 的正交投影为 $P_m$，则实际矩阵 $A_m=P_mT|_{H_m}$ 在这组基下的元素为
$$
(A_m)_{ij}=m\int_{I_i}\int_{I_j}K(t,s)\,\mathrm ds\,\mathrm dt .
\tag{13.5}
$$
其零延拓满足
$$
\|T-P_mTP_m\|\le\omega_K(1/m),
\quad
\omega_K(h)=\sup_{\substack{(t,s),(t',s')\in[0,1]^2\\\max\{|t-t'|,|s-s'|\}\le h}}
|K(t,s)-K(t',s')|.
\tag{13.6}
$$

**证明。** 由于区间长度为 $1$，$\|f\|_1\le\|f\|_2$。因而积分只取决于 $f$ 的等价类，且 $|Tf(t)|\le\|K\|_\infty\|f\|_2$ 对每个 $t$ 成立，给出 $\|Tf\|_2\le\|K\|_\infty\|f\|_2$。核的一致连续性还给出 $Tf$ 的连续代表，因为
$$
|(Tf)(t)-(Tf)(t')|\le\omega_K(|t-t'|)\|f\|_1.
$$
Fubini 定理可交换两个积分：被积函数 $K(t,s)f(s)\overline{g(t)}$ 的绝对值的积分至多为 $\|K\|_\infty\|f\|_1\|g\|_1<\infty$。交换后用 $K(t,s)=\overline{K(s,t)}$，即得 $\langle Tf,g\rangle=\langle f,Tg\rangle$。

基的正交归一性来自 $|I_i|=1/m$ 及各段除端点外两两不交。将基向量代入 $(A_m)_{ij}=\langle T\phi_j,\phi_i\rangle$，即得 (13.5)。正交投影将 $f$ 在各段上的值替换为该段的均值 $m\int_{I_j}f$。分别对输入和输出作上述投影，得 $P_mTP_m$ 的积分核 $K_m$ 在 $I_i\times I_j$ 上取常值
$$
m^2\int_{I_i}\int_{I_j}K(u,v)\,\mathrm dv\,\mathrm du .
$$
在同一矩形内，两点的最大坐标距离至多为 $1/m$，故 $|K(t,s)-K_m(t,s)|\le\omega_K(1/m)$。对差核使用前述范数估计，给出 (13.6)。右端由一致连续性趋于零，$P_mTP_m$ 有限秩，故由定理 12.5 得 $T$ 紧。这里用到了核的直接误差界，即使不另证 $P_m$ 在整个 $L^2$ 中强收敛到 $I$，也能验证这个算子的近似。命题 13.8 的第二项证明只需算子范数误差趋零；第一项另需所选特征向量 $u$ 满足 $P_m u\to u$。这里非零特征向量有连续代表，而分段均值一致逼近连续函数，故 $\|P_m u-u\|_2\to0$ 对这些向量成立，非零谱的双向验证均可使用。

**例题 13.10（两个特征方向的网格计算）。** 令 $u(t)=t-1/2$，取 $K(t,s)=1+u(t)u(s)$。求出 $T$ 的非零特征值，并计算 $m$ 段压缩后的变化。

**解。** 核公式给出 $Tf=\langle f,1\rangle\,1+\langle f,u\rangle u$。由于 $\langle 1,u\rangle=0$、$\|1\|_2^2=1$、$\|u\|_2^2=1/12$，其两个非零特征值为 $1$ 与 $1/12$；两向量张成空间的正交补在核中。压缩后，$P_m 1=1$，而 $u_m=P_m u$ 在每个小区间上取中点处的 $u$ 值，且 $\langle 1,u_m\rangle=0$。由投影的自伴性，压缩的两个独立方向在 $u_m\ne0$ 时为 $1$ 与 $u_m$。后一特征值为 $\|u_m\|_2^2$。在每段上，$u-u_m$ 就是到中点的有符号距离，因此
$$
\|u-u_m\|_2^2=m\frac{(1/m)^3}{12}=\frac{1}{12m^2},
\qquad
\|u_m\|_2^2=\frac1{12}\left(1-\frac1{m^2}\right).
$$
故当 $m\ge2$ 时两个非零矩阵特征值为 $1$ 和 $(1-m^{-2})/12$。$m=1$ 的矩阵只有一个特征值 $1$；零延拓虽然有零方向，不能给这个 $1\times1$ 矩阵多算一个特征值。

定理 13.4 中的谱分解以紧性为假设。非紧自伴算子未必具有特征向量。例如，$L^2([0,1])$ 上的乘法算子 $Mf(t)=t f(t)$ 有界自伴。方程 $Mf=\lambda f$ 蕴含 $f$ 在单点集 $\{t:t=\lambda\}$ 之外几乎处处为零，故 $f=0$。因此需要比可数特征向量展开更一般的自伴算子谱理论。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1（模最大的特征值可能为负）。** 在复 $\ell^2$ 中令 $De_j=(-1)^j e_j/j$。证明 $D$ 紧自伴，求出 $\|D\|$、单位球面上 $q_D$ 的上确界与下确界，以及 $\sigma(D)$。特别说明 $0$ 是否是特征值，以及只取最大正读数是否能测出 $\|D\|$。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2（紧而不自伴）。** 在复 $\ell^2$ 中令 $Se_j=e_{j+1}/j$。证明 $S$ 是有界紧算子，但无任何特征值。进一步证明 $\sigma(S)=\{0\}$。提示：估计 $\|S^k\|$，不要只把逆算子的级数用在 $|z|>\|S\|$ 的情形。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3（压缩是否真正纳入了所需方向）。** 在 $\ell^2$ 中令 $T x=\langle x,e_1\rangle e_1+\tfrac12\langle x,e_2\rangle e_2$。令 $H_n=\operatorname{span}\{e_2,\ldots,e_{n+1}\}$。求每个实际压缩矩阵的非零特征值及 $\|T-P_nTP_n\|$，并指出定理 13.7 的哪个条件失效。再将 $H_n$ 改为 $\operatorname{span}\{e_1,\ldots,e_n\}$，比较误差。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4（从连续核读出边值问题）。** 在实或复 $L^2([0,1])$ 上取 $K(t,s)=\min\{t,s\}$。证明它的非零特征值恰为 $\lambda_j=((j-\tfrac12)\pi)^{-2}$（$j\ge1$），给出特征函数，并把 $m$ 段等距 Galerkin 矩阵的每个元素算成显式公式。提示：对 $\lambda\ne0$ 的特征函数先取连续代表，再求 $Tf$ 的二阶导数及端点值。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5（重特征值时量到空间的距离）。** 设 $T$ 紧自伴，$\lambda$ 是其一个非零特征值，$E_\lambda$ 为相应的特征空间，$P_\lambda$ 为到它的正交投影。设 $d>0$ 满足 $d\le|\lambda|$ 且 $|\mu-\lambda|\ge d$ 对每个不同于 $\lambda$ 的非零特征值 $\mu$ 成立。证明对任意 $x$ 有
$$
\|x-P_\lambda x\|\le d^{-1}\|(T-\lambda I)x\| .
$$
若单位向量 $w_n\in H_n$ 满足 $A_nw_n=\mu_n w_n$，应用此估计界定 $\operatorname{dist}(w_n,E_\lambda)$，并解释为什么这个界本身不能选出重特征空间中唯一的单位向量。

</div>
