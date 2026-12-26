# 习题解答

## 第一章

<div data-mb-solution="fda-01-01-answer" data-mb-for="fda-01-01">

**解 1.1。** 样本均值为零。令 $v=u+w$，两个中心化样本为 $v,-v$，所以

$$
Cf=\tfrac12(\langle v,f\rangle v+\langle -v,f\rangle(-v))
=\langle v,f\rangle v.
$$

由于 $\|v\|^2=2$，唯一正特征值为 $2$，可取单位方向 $(u+w)/\sqrt2$。在它上的两个分数分别为 $\sqrt2,-\sqrt2$。二者的投影都等于自身，因此取这条一维线作重构空间时误差为零，这也达到了理论下界。

</div>

<div data-mb-solution="fda-01-02-answer" data-mb-for="fda-01-02">

**解 1.2。** 原样本之和为零，加入第四条零曲线后均值仍为零。第四条曲线对分子中的协方差和没有贡献，分母从 $3$ 改为 $4$，故新算子是原算子的 $3/4$。正特征值相应变为 $(3/4)(8/3)=2$ 和 $(3/4)2=3/2$。保留方向 $u$ 时达到最小平均剩余能量 $3/2$。也可以直接将三个非零的余项平方 $1,1,4$ 除以新的样本数 $4$。

</div>

<div data-mb-solution="fda-01-03-answer" data-mb-for="fda-01-03">

**解 1.3。** 样本均值为零，协方差为 $C=\frac12 P_V$，其中 $V=\operatorname{span}\{u,w\}$。沿任意单位曲线 $e$ 的被保留能量为 $\langle Ce,e\rangle=\frac12\|P_Ve\|^2$，它在且仅在 $e\in V$ 时等于最大值 $1/2$。所以所有最优一维空间恰为 $V$ 中的各条直线。总能量为 $1$，剩余能量恒为 $1/2$。在 $V$ 内与任一选中方向正交的另一方向也有 $1/2$ 的方差，这个例子没有由数据决定的第一方向。

</div>

<div data-mb-solution="fda-01-04-answer" data-mb-for="fda-01-04">

**解 1.4。** 设 $g(t)=\prod_{j=1}^m(t-t_j)$。这是一个非零的连续多项式，在所有采样点等于零。它的平方在某个非空的相对开区间上为正，所以 $\|g\|>0$。取单位曲线 $u=g/\|g\|$。样本 $(0,0)$ 和 $(u,-u)$ 在网格上给出完全相同的零读数。前一组中心化样本全为零，协方差为零。后一组均值也为零，但其协方差为 $f\mapsto\langle u,f\rangle u$，只在 $u$ 的方向留下了特征值 $1$。

</div>

<div data-mb-solution="fda-01-05-answer" data-mb-for="fda-01-05">

**解 1.5。** 写 $v_i=x_i-\bar x_w$，定义 $Aa=\sum_i\sqrt{w_i}a_i v_i$。权重协方差是 $AA^\ast$，所以它的 Gram 矩阵为

$$
G_{ij}=\sqrt{w_iw_j}\langle v_i,v_j\rangle .
$$

向量 $a_i=\sqrt{w_i}$ 时，$Aa=\sum_i w_i v_i=0$，所以该向量在 $G$ 的核中。样本 $0,2u$ 的加权均值是 $3u/2$，两个中心化样本为 $-3u/2,u/2$。方差为 $\frac14(3/2)^2+\frac34(1/2)^2=3/4$，且所有样本都在 $u$ 的线内，所以这就是唯一正特征值。

</div>

## 第二章

<div data-mb-solution="fda-02-01-answer" data-mb-for="fda-02-01">

**解 2.1。** 对固定的 $f$，内积 $\langle X,f\rangle=A\int_0^1 f(s)\,\mathrm ds+B\int_0^1 s f(s)\,\mathrm ds$ 的期望为零，故均值曲线是零。用独立且中心化的 $A,B$ 计算双线性协方差，交叉项期望为零，所以

$$
(Cf)(t)=\int_0^1 f(s)\,\mathrm ds
       +2t\int_0^1 s f(s)\,\mathrm ds .
$$

值域在 $\operatorname{span}\{1,t\}$ 中。若这个空间中的 $f$ 满足 $Cf=0$，由 $1,t$ 线性独立可得 $f$ 与 $1,t$ 都正交，只能为零。限制到这个二维空间因此满射，秩为 $2$。迹为

$$
\mathbb E\|X\|^2=\mathbb E A^2+ \mathbb E(AB)+\tfrac13\mathbb E B^2
=1+\tfrac23=\tfrac53.
$$

</div>

<div data-mb-solution="fda-02-02-answer" data-mb-for="fda-02-02">

**解 2.2。** 两个符号各有概率 $2^{-j-1}$，所以出现第 $j$ 个方向的总概率是 $2^{-j}$。于是

$$
\mathbb E\|X\|=\sum_{j\ge1}2^{-j/2}<\infty,\qquad
\mathbb E\|X\|^2=\sum_{j\ge1}1=\infty.
$$

写 $f_j=\langle f,e_j\rangle$、$g_j=\langle g,e_j\rangle$。出现任一符号的第 $j$ 个样本时，两个读数之积都是 $2^j f_jg_j$。用该方向的总概率乘上这个量，贡献为 $f_jg_j$。该级数绝对收敛，因为 $\sum_j|f_jg_j|\le\|f\|\|g\|$。于是期望恰为 $\sum_j f_jg_j=\langle f,g\rangle$。按双线性读数得到的算子是恒等算子。它把相互距离恒为 $\sqrt2$ 的 $e_j$ 原样留下，故单位球的像没有紧闭包。这里每个方向的方差都有限，定理 2.3 所要求的总体平方能量却发散。

</div>

<div data-mb-solution="fda-02-03-answer" data-mb-for="fda-02-03">

**解 2.3。** 由于 $\sum_j j^{-2}<\infty$，部分和的范数尾平方等于 $\sum_{j>m}j^{-2}$，与符号无关。于是部分和在 $H$ 中一致收敛到可测曲线，并且 $\mathbb E\|X\|^2=\sum_jj^{-2}<\infty$。各系数均值为零，任两个不同系数的乘积期望也为零。第 $j$ 个系数平方为 $j^{-2}$，所以 $Ce_j=j^{-2}e_j$。

逐次比较递减函数 $x\mapsto x^{-2}$ 在相邻整数区间上的积分与端点值。对 $m\ge1$ 得

$$
\frac1{m+1}=\int_{m+1}^\infty x^{-2}\,\mathrm dx
\le\mathbb E\|X-P_mX\|^2=\sum_{j>m}j^{-2}
\le\int_m^\infty x^{-2}\,\mathrm dx=\frac1m.
$$

</div>

<div data-mb-solution="fda-02-04-answer" data-mb-for="fda-02-04">

**解 2.4。** 写 $Z_i=X_i-\mu$、$\bar Z=n^{-1}\sum_iZ_i$。用第一章的经验协方差定义并展开中心化内积，得到

$$
\langle\widehat C f,g\rangle=
\frac1n\sum_i\langle Z_i,f\rangle\langle Z_i,g\rangle
-\langle\bar Z,f\rangle\langle\bar Z,g\rangle .
$$

第一项的期望等于 $\langle Cf,g\rangle$。第二项展开有 $n^2$ 个读数乘积。不同行的两个读数独立且均值为零，所以交叉项期望为零。$n$ 个同一行的乘积各有期望 $\langle Cf,g\rangle$，除以 $n^2$ 后得到 $\langle Cf,g\rangle/n$。因此

$$
\mathbb E\langle\widehat C f,g\rangle=\frac{n-1}{n}\langle Cf,g\rangle,
$$

将 $\widehat C$ 乘以 $n/(n-1)$，即将原来经验求和的分母改成 $n-1$，给出各双线性读数无偏的算子。

</div>

<div data-mb-solution="fda-02-05-answer" data-mb-for="fda-02-05">

**解 2.5。** 设 $f_1,f_2$ 是 $E$ 的正交归一基，记 $a_j=\|P_Ee_j\|^2$。由 Parseval 等式，$0\le a_j\le1$ 且 $\sum_j a_j=2$。利用 $Ce_j=4^{-j}e_j$ 和非负求和，得到

$$
\mathbb E\|P_E X\|^2
=\sum_{k=1}^2\langle Cf_k,f_k\rangle
=\sum_{j\ge1}4^{-j}a_j.
$$

第两个位置以后的总权重为 $(1-a_1)+(1-a_2)$，且这些位置的特征值都至多为 $4^{-3}$。因此上式至多为 $4^{-1}+4^{-2}$，且若取到等号，须有 $a_1=a_2=1$。取 $E=\operatorname{span}\{e_1,e_2\}$ 确能达到这个上界，也是唯一的二维达到者。由正交投影的勾股定理和 $\mathbb E\|X\|^2=1/3$，最小剩余能量为 $1/3-1/4-1/16=1/48$。

</div>
