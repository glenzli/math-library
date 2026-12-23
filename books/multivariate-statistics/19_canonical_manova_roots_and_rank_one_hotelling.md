# 第十九章　组别造成的差异，最强方向与总体差异一样吗

一组试验的均值差可能全在一条轴上，也可能同时分散到几条不太强的轴上。上一章的 Wilks 行列式只报一个数字，看不见这两种形状。把组内散布先变成单位量纲，再找组间散布的主轴，就得到一组可以解释的对比方向；它们既能重建 Wilks 比值，也能说明其他多元检验究竟把注意力放在哪儿。只有两组时组间散布是秩一的，到那时这些看似不同的摘要都会归结为同一个熟悉的数：两样本 Hotelling 统计。

## 19.1　先用组内散布量尺，再比较组间差

沿用[第十八章](18_manova_projection_and_exact_wilks_lambda.md)的组内与组间散布 $E,H$，假设 $E$ 正定。记
$$
C=E^{-1/2}HE^{-1/2},\qquad
\lambda_1\ge\cdots\ge\lambda_p\ge0
$$
为 $C$ 的特征值，称为广义特征根。由 $H$ 半正定且秩至多 $q=g-1$，最多 $\min(p,q)$ 个根严格为正。

**命题 19.1（广义根的最优方向）。** 单条方向上最大组间组内散布比为
$$
\max_{v\ne0}\frac{v^\mathsf THv}{v^\mathsf TEv}=\lambda_1.
$$
若同时选取 $r$ 个在 $E$ 量尺下标准正交的方向，写作 $V^\mathsf TEV=I_r$，则 $\operatorname{tr}(V^\mathsf THV)$ 最大为前 $r$ 个根之和。取 $v_j=E^{-1/2}u_j$，其中 $u_j$ 是 $C$ 的标准正交特征向量，可达到这些最大值，并满足
$$
H v_j=\lambda_j E v_j.
\tag{19.1}
$$

**证明。** 置 $u=E^{1/2}v$，则散布比成为 $u^\mathsf TCu/\|u\|^2$，由谱分解，其最大值是最大特征根。多方向时令 $U=E^{1/2}V$，有 $U^\mathsf TU=I_r$，$\operatorname{tr}(V^\mathsf THV)=\operatorname{tr}(C U U^\mathsf T)$。在 $C$ 的特征基下，正交投影 $UU^\mathsf T$ 的对角权重介于 $0$ 与 $1$，和为 $r$。给定递减的各根，线性加权和的最大值不超过将这 $r$ 份权重都填给前 $r$ 个根的结果；选相应特征子空间恰达之。将 $C u_j=\lambda_j u_j$ 左乘 $E^{1/2}$ 得 (19.1)。方向若落在重复根的空间中，不需唯一；判断该子空间比执着某一个正负号的向量更有意义。

## 19.2　有些摘要偏重一根，有些摘要累加整组

**命题 19.2（四种多元散布摘要的谱表示）。** 对上述矩阵，
$$
\begin{aligned}
\text{Wilks:}\quad &\Lambda=\prod_j(1+\lambda_j)^{-1},\\
\text{Pillai:}\quad &V=\operatorname{tr}\bigl(H(E+H)^{-1}\bigr)
  =\sum_j\frac{\lambda_j}{1+\lambda_j},\\
\text{Hotelling–Lawley:}\quad &U=\operatorname{tr}(E^{-1}H)=\sum_j\lambda_j,\\
\text{Roy:}\quad &L=\lambda_1 .
\end{aligned}
\tag{19.2}
$$
有的写法把 Roy 摘要改成 $\lambda_1/(1+\lambda_1)$，它给出相同的样本排序。

**证明。** 用 $E+H=E^{1/2}(I+C)E^{1/2}$，取行列式得到首行。对 Pillai 与 Hotelling–Lawley，分别用迹的循环性质化为 $\operatorname{tr}(C(I+C)^{-1})$ 与 $\operatorname{tr}(C)$，再对 $C$ 作谱分解。Roy 是命题 19.1 的最大比值，单调变换不改排序。

例如比较两份试验，其有效根分别为 $(4,0)$ 和 $(2,2)$。Wilks 比值分别为 $1/5$ 和 $1/9$，后者更小；Pillai 分别 $4/5$ 和 $4/3$，也偏重分散的第二份；Hotelling–Lawley 都是 $4$；Roy 最大根则取第一份的 $4$。所以仅凭「所有方法都检测均值」不能说它们会按同一顺序挑出试验。要用任何一个量作显著性判断，得按该统计量的原假设分布另外标定；不能拿一个摘要的临界值给另一个用。

## 19.3　只有一个组间方向时，回到两样本检验

**定理 19.3（两组时的 Hotelling 对应）。** 当 $g=2$，令 $d=\bar Y_1-\bar Y_2$、$c=1/n_1+1/n_2$、$\nu=N-2$。记 $S_{\rm p}=E/\nu$。则 $H=c^{-1}dd^\mathsf T$，最多一个非零广义根
$$
\lambda = \frac{T^2}{\nu},\qquad T^2=c^{-1}d^\mathsf TS_{\rm p}^{-1}d.
$$
因此 $\Lambda=(1+T^2/\nu)^{-1}$。在高斯原假设下，
$$
\Lambda\sim\operatorname{Beta}\!\left(\frac{\nu-p+1}{2},\frac p2\right),\qquad
\frac{\nu-p+1}{p}\,\frac{1-\Lambda}{\Lambda}\sim F_{p,\nu-p+1}.
\tag{19.3}
$$

**证明。** 两个组均值到全体均值的差分别是 $(n_2/N)d$ 与 $-(n_1/N)d$。代入组间散布给
$H=(n_1n_2/N)dd^\mathsf T=c^{-1}dd^\mathsf T$。白化后仍是秩至多一，其可能非零的根恰为迹 $c^{-1}d^\mathsf TE^{-1}d=T^2/\nu$，代入 (19.2) 得到第一结论。

正态原假设下，第十八章的独立 Beta 乘积分布具有第二参数全为 $q/2=1/2$。写第 $j$ 个第一参数为 $a_j=(\nu-j+1)/2$。对任意非负整数 $r$，其 $r$ 阶矩为 $(a_j)_r/(a_j+1/2)_r$，这里 $(a)_r=a(a+1)\cdots(a+r-1)$。因为 $a_j+1/2=a_{j-1}$ 当 $j\ge2$，乘积约成 $(a_p)_r/(a_1+1/2)_r$，即形状 $(a_p,p/2)$ 的 Beta 矩。在 $[0,1]$ 上，多项式矩由一致逼近确定分布，故得 (19.3) 第一式。再将这个 Beta 写作 $Q_1/(Q_1+Q_2)$，其中 $Q_1,Q_2$ 为自由度 $\nu-p+1,p$ 的独立卡方，$(1-\Lambda)/\Lambda=Q_2/Q_1$，作自由度缩放即得 $F$ 式。这与[第六章](06_two_sample_hotelling.md)的两样本 $T^2$ 校准完全相同。

两组的组间散布只有一个可能的非零根，(19.2) 中不同摘要就只是这一个根的单调重写；三组以上出现多方向差异，才真正有必要区分它们给不同类型的证据多少权重。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 取 $E=\operatorname{diag}(2,8)$、$H=\left(\begin{smallmatrix}2&4\\4&8\end{smallmatrix}\right)$。求广义根、一个在 $E$ 量尺下归一的主方向，以及四种摘要。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 两个试验的广义根分别是 $(3,3,0)$ 与 $(6,0,0)$。比较四种摘要会把哪一个试验排在更强证据的一侧，并说明为什么这些排序不能直接当作实际的显著性判断。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 两组、三个响应维度，$\nu=11$。在原假设下写出 $\Lambda$ 的单个 Beta 分布及等价的 $F$ 分布。若观测 $\Lambda=1/4$，换成 $F$ 刻度后统计量是多少？

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 若用可逆矩阵 $B$ 同时改写响应坐标，$E'=B^\mathsf T E B,H'=B^\mathsf T H B$。证明所有广义根保持不变，而最优方向在新坐标下如何改写。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 若响应只有一维而组数 $g>2$，为什么 (19.2) 的多个摘要仍给同一个样本排序？写出与唯一广义根对应的单变量 $F$ 统计量。

</div>
