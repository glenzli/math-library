# 第八十九章　增广 Fredholm 指数怎样记录投影类并保持稳定

有限增广给每个模 Fredholm 算子提供了一个有限生成投射的核，但增广列的数目和选择都不是唯一的。如果单独记录这个核，它会随着额外坐标的数目改变。正确的做法是用 Grothendieck 群的形式差把核的投影类和增广自由模的投影类相减。本章证明这个差确实与增广选择无关，且对连续变形、模紧扰动和算子复合具有所需的稳定性。最后在标准无限列模中用投影控制移位方向，显式实现每个可能的指数类。

## 89.1　指数与增广选择无关

沿用[第八十八章](88_hilbert_module_fredholm_operators_and_finite_augmentations.md)的非零含幺 $\mathcal A$ 和标准无限列模 $H=H_\mathcal A$。对于任意代数有限生成 Hilbert 模 $M$，定理 74.1 给出一个投影 $p\in M_n(\mathcal A)$ 使 $M\cong p\mathcal A^n$。记 $[M]=[p]$ 于 $K_0(\mathcal A)$。命题 74.3 说明两个投影表示若代数同构，则有矩形部分等距，故此类良定义；直接和则对应块对角投影。

对模 Fredholm 算子 $T$，取任意可伴随 $B:\mathcal A^m\to H$ 使 $R_B=(T,B)$ 满射，允许 $m=0$。由定理 88.2 存在这样的选择，且 $\ker R_B$ 有有限生成投射结构。定义
$$
\operatorname{ind}_{\mathcal A}(T)
=[\ker R_B]-[\mathcal A^m]\in K_0(\mathcal A).
$$

**定理 89.1（增广独立性）。** 上述形式差不依赖于选择 $m,B$。

**证明。** 给两个增广 $B_1:\mathcal A^m\to H$ 和 $B_2:\mathcal A^n\to H$，令 $R_1=(T,B_1)$、$R_2=(T,B_2)$，均满射。将它们拼成 $R=(R_1,B_2)$，它当然满射，作为 $T$ 的增广使用了 $m+n$ 个自由坐标。记 $Q_1=R_1^*(R_1R_1^*)^{-1}$，由引理 88.1，$R_1Q_1=1_H$。则下面映射是右模线性双射：
$$
\ker R_1\oplus\mathcal A^n\longrightarrow\ker R,\qquad
(k,b)\longmapsto(k-Q_1B_2b,b).
$$
其像属于核，因为 $R_1k=0$ 且 $R_1Q_1B_2b=B_2b$。反过来，若 $(x,b)\in\ker R$，则 $R_1x=-B_2b$，故 $(x+Q_1B_2b,b)$ 落在左侧，并且正好给所示映射的原像。因此代数同构成立，两边有限生成投射，由命题 74.3 也具有酉模同构。

于是
$$
[\ker R]=[\ker R_1]+[\mathcal A^n].
$$
同样地交换两个增广列（这只是源模的分量重排），得到 $[\ker R]=[\ker R_2]+[\mathcal A^m]$。把两式各减去 $[\mathcal A^{m+n}]$，得两个指数相等。证明只用 $K_0$ 群中的相减，不要求原投影幺半群具有消去性质。

例如 $T$ 若本来满射，可以取 $m=0$，指数就是 $[\ker T]$；如果 $T$ 可逆，则其指数为零。但一般不能仅从 Fredholm 性断言原核和原余核都可以用这种类表示。

## 89.2　连续变形与模紧扰动

**定理 89.2（指数的局部常值性）。** 模 Fredholm 算子的指数在 Fredholm 集合中局部常值。因此连续 Fredholm 路径的指数恒定，任意模紧扰动 $K$ 满足 $\operatorname{ind}_{\mathcal A}(T+K)=\operatorname{ind}_{\mathcal A}(T)$。

**证明。** 给定 $T_0$，选使 $R_0=(T_0,B)$ 满射的有限增广。对近邻 $T$，保持同一个 $B$，有 $R_T R_T^*=TT^*+BB^*$ 范数接近正可逆元 $R_0R_0^*$，故仍正可逆（可逆集合由 Neumann 级数知为开放）。这样 $R_T$ 仍满射。Fredholm 集合本身也是开放的，因为商映射连续且可逆集合开放。

于是对足够靠近的 Fredholm $T$，其核投影
$$
e_T=1-R_T^*(R_T R_T^*)^{-1}R_T
$$
范数连续依赖 $T$，原因是乘法、伴随、逆映射连续。取邻域足够小使 $\|e_T-e_{T_0}\|<1$。由引理 17.1，存在源模可伴随酉元把 $e_{T_0}$ 共轭为 $e_T$，其核模于是酉同构，故代表同一个投影类。减去同一个自由增广类，指数相等。

对连续 Fredholm 路径，局部常值映射在连通参数区间上恒定。若 $K\in\mathcal K(H)$，路径 $T+tK$ 的商像固定为 $q(T)$，全程 Fredholm，因而指数保持。

## 89.3　复合算子的指数为何相加

**定理 89.3（指数乘法公式）。** 对两个模 Fredholm 算子 $S,T\in\mathcal L(H)$，有
$$
\operatorname{ind}_{\mathcal A}(ST)
=\operatorname{ind}_{\mathcal A}(S)+\operatorname{ind}_{\mathcal A}(T).
$$

**证明。** 取满射增广 $R_T=(T,B_T):H\oplus\mathcal A^m\to H$ 和 $R_S=(S,B_S):H\oplus\mathcal A^n\to H$。则
$$
R=R_S\circ(R_T\oplus1_{\mathcal A^n})
=(ST,SB_T,B_S)
$$
满射，是 $ST$ 的一个允许增广。由引理 88.1，$Q_T=R_T^*(R_T R_T^*)^{-1}$ 为右逆。构造双射
$$
\ker R_T\oplus\ker R_S\to\ker R,\qquad
(k,(y,b))\longmapsto(k+Q_Ty,b).
$$
由于 $R_T(k+Q_Ty)=y$，其像确属 $\ker R$（后一次计算 $R_S(y,b)=0$）。若 $(x,b)\in\ker R$，则 $(R_Tx,b)\in\ker R_S$，且 $x-Q_TR_Tx\in\ker R_T$，因此逆映射为
$$
(x,b)\longmapsto(x-Q_TR_Tx,\,(R_Tx,b)).
$$
由此两边代数同构，且都是有限生成投射模，故核类相加：
$$
[\ker R]=[\ker R_T]+[\ker R_S].
$$
减去 $[\mathcal A^{m+n}]=[\mathcal A^m]+[\mathcal A^n]$ 就得到指数公式。这里不需要把原始算子的核余核排成精确列，而是对已知可裂的满射增广直接分解核。

## 89.4　用投影控制移位方向

取任意投影 $p\in M_k(\mathcal A)$，在模 $H^{(k)}=\bigoplus_{n\ge0}\mathcal A^k$ 上记 $D_p$ 为每层左乘 $p$ 的正交投影，$S$ 为向右移一层的等距算子，$P_0$ 为首层投影。按有限坐标重排有 $H^{(k)}\cong H_\mathcal A$，所以可将以下算子移回标准模。由于 $D_p$ 与 $S,S^*$ 及 $P_0$ 交换，令
$$
T_p=SD_p+(1-D_p).
$$
它在 $p$ 分量上右移，在互补分量上保持不动。直接得
$$
T_p^*T_p=1,\qquad T_p T_p^*=1-P_0D_p.
$$
首层投影 $P_0$ 模紧，所以它和其伴随均模 Fredholm。

**命题 89.4（指数可实现的投影类）。** 上述 $T_p$ 满足
$$
\operatorname{ind}_{\mathcal A}(T_p)=-[p],\qquad
\operatorname{ind}_{\mathcal A}(T_p^*)=[p].
$$
每个 $K_0(\mathcal A)$ 类都是某个标准无限列模 Fredholm 算子的指数。

**证明。** 令 $i_0:\mathcal A^k\to H^{(k)}$ 为首层包含，取增广 $R=(T_p,i_0p)$，则
$$
RR^*=T_pT_p^*+i_0pi_0^*=1-P_0D_p+P_0D_p=1.
$$
它满射。$T_p$ 的值域与 $i_0p\mathcal A^k$ 正交，因其值域投影为 $1-P_0D_p$，后者恰为互补投影的像。故 $T_px+i_0pa=0$ 蕴含 $T_px=0$（即 $x=0$）及 $pa=0$。因此 $\ker R\cong (1_k-p)\mathcal A^k$，指数为
$$
[(1_k-p)\mathcal A^k]-[\mathcal A^k]=-[p].
$$
另一方面 $T_p^*$ 本身满射，由 $T_p^*T_p=1$；其核为 $P_0D_p H^{(k)}$，酉同构于 $p\mathcal A^k$，故不需额外增广，指数恰为 $[p]$。

任意 $K_0(\mathcal A)$ 元素可写为差 $[p]-[q]$。对这两个（可能矩阵大小不同的）投影构造相应 $T_p,T_q$，分别通过标准坐标重排移到同一个 $H_\mathcal A$。重排保持模紧性与指数：增广坐标不变，只需同时将增广行的源 $H$-分量及目标 $H$ 作酉同构，得到同构的核。再用定理 89.3，$T_p^*T_q$ 的指数就是 $[p]-[q]$。这个实现不需要预先列出 $K_0(\mathcal A)$ 的生成元。

## 习题

[查看本章题解](SOLUTIONS.md#第八十九章)

<div data-mb-exercise="ch89-ex01">

**练习 89.1（可逆元与其模紧扰动）。** 证明任何可逆模算子指数为零，且 $1_H+K$ 对任意模紧 $K$ 都有零指数，即使它本身不可逆。

</div>

<div data-mb-exercise="ch89-ex02">

**练习 89.2（为何零核仍不说明指数计算结束）。** 沿用练习 88.2 的对角 Fredholm 算子 $T$。利用练习 88.3 的增广核求 $\operatorname{ind}_{\mathcal A}(T)$，解释为何不能只借原核为零作这个计算。

</div>

<div data-mb-exercise="ch89-ex03">

**练习 89.3（伴随反转指数）。** 模 Fredholm $T$ 的伴随也是 Fredholm。证明 $T^*T$ 可经 Fredholm 路径连到单位，并由乘法公式得 $\operatorname{ind}_{\mathcal A}(T^*)=-\operatorname{ind}_{\mathcal A}(T)$。

</div>

<div data-mb-exercise="ch89-ex04">

**练习 89.4（标准标量移位的指数）。** 取 $\mathcal A=\mathbb C$。利用 $K_0(\mathbb C)\cong\mathbb Z$ 的秩坐标，计算 $S^n$、$(S^*)^m$ 以及 $(S^*)^mS^n$ 的指数（$m,n\ge0$）。

</div>

<div data-mb-exercise="ch89-ex05">

**练习 89.5（不只记录一个整数）。** 设 $\mathcal A=\mathbb C\oplus\mathbb C$，$p=(1,0)$、$q=(0,1)$。求 $T_p,T_q$ 的指数及 $T_p^*T_q$ 的指数，在 $K_0(\mathcal A)\cong\mathbb Z^2$ 的秩坐标中表示。

</div>
