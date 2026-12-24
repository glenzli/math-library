# 第三十七章　Lefschetz 特征标与表示球面的等变 Euler 量

Burnside 环值的等变 Euler 示性数记录全部子群固定空间。另一方面，群作用在上同调群上也提供线性表示，其交错迹形成虚特征标。对有限群单纯作用，这两类数据如何对应，又有什么区别？本章用有限链复形的迹恒等式说明群元的 Lefschetz 数就是其固定空间的 Euler 示性数，得到从 Burnside 元素到虚特征标的关系。随后研究结合空间（join）及正交表示球面的约化 Euler 元素，直接计算固定表示维数的奇偶性怎样决定所有标记。

## 37.1　链复形交错迹的消去

令 $C_*$ 为有限维、仅有限个次数非零的有理链复形，$L:C_*\to C_*$ 为链自映射。记循环空间 $Z_r=\ker\partial_r$，边界空间 $B_r=\operatorname{im}\partial_{r+1}$。

**引理 37.1（Hopf 迹公式）。** 有
$$
\sum_r(-1)^r\operatorname{tr}(L|C_r)=
\sum_r(-1)^r\operatorname{tr}(L_*|H_r(C_*)).
\tag{37.1}
$$

**证明。** 因 $L$ 与边界交换，所有 $Z_r,B_r$ 都是 $L$ 的不变子空间。对两个短正合列
$$
0\to Z_r\to C_r\to B_{r-1}\to0,\qquad
0\to B_r\to Z_r\to H_r\to0
$$
选取适配不变子空间的基，线性变换矩阵为分块上三角，故整体迹是子空间及商空间迹之和。于是
$$
\operatorname{tr}(L|C_r)=
\operatorname{tr}(L|B_r)+\operatorname{tr}(L_*|H_r)
+\operatorname{tr}(L|B_{r-1}).
$$
对所有次数取交错和，$B_r$ 的两项分别出现在次数 $r$ 与 $r+1$，符号相反而消去，剩下 (37.1)。证毕。

## 37.2　等变 Euler 元素与 Lefschetz 数

令 $X=|K|$ 为有限等变多面体，可取无反转且顶点按原面维数排列的重心细分模型。定向因而由群作用保持。定义群元 $g$ 的 Lefschetz 数为
$$
\Lambda_X(g)=\sum_r(-1)^r\operatorname{tr}(g_*|H_r(X;\mathbb Q)).
$$

**定理 37.1（固定空间 Euler 与 Lefschetz 特征标）。** 对每个 $g\in G$，
$$
\Lambda_X(g)=\chi(X^{\langle g\rangle})
=\Phi_{\langle g\rangle}(\chi^G(X)).
$$

**证明。** 在选定的无反转定向模型中，$g_\#$ 在每个有向单纯链基上给出一个置换，不引入负号。所以每阶迹恰为被其固定的有向单纯形数。应用引理 37.1，Lefschetz 数等于这些单纯形数的交错和。无反转条件保证集合意义下固定的单纯形逐点固定，而固定点集正是这些单纯形组成的子复形，于是交错和为 $\chi(X^{\langle g\rangle})$。第三十六章的标记公式给其余等式。证毕。

也可把映射 $[S]\mapsto[\mathbb Q[S]]$ 线性延拓到虚有理表示的 Grothendieck 群，其中 $\mathbb Q[S]$ 是基由有限 $G$ 集 $S$ 标记的置换表示。对每个群元，其特征值迹为 $|S^{\langle g\rangle}|$，故定理 37.1 表明 $\chi^G(X)$ 的线性化具有虚特征标 $\Lambda_X$。这一特征标只直接读取循环子群标记，而完整 Burnside 元素通过全部子群标记保留更多类型的固定信息（第二章和第三章关于四元群的例子已经展示逐元素的固定计数不必确定全部子群固定数据）。

## 37.3　结合空间与约化等变 Euler 元素

对非空有限复形 $K,L$ 的实现定义结合（join）
$$
X*Y=(X\times Y\times[0,1])/\sim,
$$
其中在 $t=0$ 时忽略 $Y$ 坐标，在 $t=1$ 时忽略 $X$ 坐标，内部不额外识别。它由有限复形的单纯结合 $K*L$ 实现：顶点组互不相交，面为两个复形中面的并，允许其中一面为空但总并不空。采用对角 $G$ 作用。定义 Burnside 环中的约化 Euler 元素 $\widetilde\chi^G(X)=\chi^G(X)-1$，$1=[G/G]$；空集也令约化量为 $-1$。

**定理 37.2（结合的约化 Euler 公式）。** 有
$$
\widetilde\chi^G(X*Y)=
-\widetilde\chi^G(X)\,\widetilde\chi^G(Y).
\tag{37.2}
$$

**证明。** 可先选无反转的等变重心细分模型 $K,L$，其结合的群作用也无反转：保持一个结合面的操作分别保持两侧的原面（不交换两个因子顶点集合），因而逐点固定其顶点。将空面添加为唯一的维数 $-1$ 的形式面，赋予符号 $(-1)^{-1}=-1$ 和群作用平凡的单点集合。若两个面 $\sigma,\tau$ 的维数分别为 $p,q$，结合维数为 $p+q+1$（包括空面一侧的情形），其符号为 $-(-1)^p(-1)^q$。结合的形式面包括两份空面结合得到的唯一空面。将带空面的各维面集合的交错和视为约化 Burnside 元素，由结合面的唯一两侧分解和 Burnside 环的乘积定义即得 (37.2)。证毕。

例如 $G$ 平凡作用于两个点组成的 $S^0$，其 Burnside 约化 Euler 元素为 $1$。因此 $X$ 的通常无约化悬挂 $X*S^0$ 满足 $\widetilde\chi^G(\operatorname{Susp}X)=-\widetilde\chi^G(X)$。

## 37.4　正交表示球面的固定标记

设 $V$ 是非零有限维实正交 $G$ 表示，$S(V)$ 为单位球面。$S(V)$ 具有有限等变多面体模型：在单位球内取一个正交基与其负向量，再取全部群平移点的凸包。所得凸多面体 $P$ 不变，含原点于内部（它至少包含原基点产生的满维交叉多面体）。从原点沿每条射线到 $\partial P$ 再径向归一化到单位球面，给出等变同胚：凸紧体含原点内部保证每条射线与边界恰有一个端点，归一化是连续双射，紧源与 Hausdorff 目标保证同胚。对 $P$ 的边界面复形按重心细分即可构造等变单纯剖分。

**命题 37.1（球面标记只依赖各固定表示维数的奇偶性）。** 记 $d_H=\dim_{\mathbb R} V^H$，则
$$
\Phi_H(\widetilde\chi^G(S(V)))=(-1)^{d_H-1}.
\tag{37.3}
$$
在 $d_H=0$ 时右侧理解为 $-1$。

**证明。** 固定球面正是 $S(V^H)$。若 $d_H=0$，它为空，约化 Euler 量为 $-1$。若 $d_H\geq1$，这是标准 $S^{d_H-1}$，绝对 Euler 示性数为 $1+(-1)^{d_H-1}$，减去平凡一点的标记一后即得所述公式。由定理 36.1，所有标记正是这些固定球面的约化量。证毕。

当 $G=C_2$ 且 $V=\mathbb R_{\rm triv}^a\oplus\mathbb R_{\rm sign}^b$ 时，单位子群的固定表示维数为 $a+b$，全群固定表示维数为 $a$。因此利用第三十六章的两个标记可以精确恢复表示球面的约化 Burnside 元素。

## 习题

[查看本章题解](SOLUTIONS.md#第三十七章)

<div data-mb-exercise="ch37-ex01" data-mb-answer="ch37-ex01-answer">

**练习 37.1（迹的交错消去）。** 对只具有次数零、一的有限有理链复形，由两个短正合列直接证明 (37.1) 的交错迹公式。

</div>

<div data-mb-exercise="ch37-ex02" data-mb-answer="ch37-ex02-answer">

**练习 37.2（圆周反射的 Lefschetz 数）。** 已知反射在 $H_0(S^1;\mathbb Q)$ 上为恒等，在 $H_1$ 上乘 $-1$，求其 Lefschetz 数，并与固定空间 Euler 示性数比较。

</div>

<div data-mb-exercise="ch37-ex03" data-mb-answer="ch37-ex03-answer">

**练习 37.3（普通球面结合）。** 用 (37.2)（平凡群）计算 $S^1*S^1$ 的约化 Euler 示性数，并与 $S^3$ 的结果比较。

</div>

<div data-mb-exercise="ch37-ex04" data-mb-answer="ch37-ex04-answer">

**练习 37.4（两维符号表示）。** 令 $G=C_2$，$V=\mathbb R_{\rm sign}^2$，写出 $S(V)$ 的两个约化标记与约化 Burnside 元素。

</div>

<div data-mb-exercise="ch37-ex05" data-mb-answer="ch37-ex05-answer">

**练习 37.5（混合二维表示）。** 令 $V=\mathbb R_{\rm triv}\oplus \mathbb R_{\rm sign}$，求 $S(V)$ 的约化 Burnside 元素，并由加回平凡一点核对绝对等变 Euler 元素。

</div>
