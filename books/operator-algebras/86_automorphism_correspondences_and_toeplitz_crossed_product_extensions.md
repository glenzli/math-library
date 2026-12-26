# 第八十六章　整数群自同构的 Toeplitz 扩张怎样来自单边张量移位

整数群作用由一个自同构及其所有正负幂组成，交叉积需要可逆的移位算子来实现这种行动。但 Fock 模只允许非负次数，因此产生元是单边等距移位而不是酉元。两种代数的差别正好集中在真空层：去掉模紧理想后，缺失的一层不再被观察，单边移位便在商中变成双边可逆行动。本章将显式写出逐次数的扭转系数、普遍交叉积与具体商之间的关系，并计算单边压缩的乘法缺陷为何模紧。

## 86.1　自同构编码到左作用的不对称对应模

设 $\mathcal A$ 非零含幺，$\beta:\mathcal A\to\mathcal A$ 为星自同构。取 $E=\mathcal A$ 标准右 Hilbert 模，右内积 $\langle x,y\rangle=x^*y$，但左作用改为
$$
\varphi(a)x=\beta^{-1}(a)x.
$$
这个选择逆作用的约定使最终的右移酉元实现 $\beta$ 而不是 $\beta^{-1}$。左表示忠实含幺，且 $\{1\}$ 是有限 Parseval 框架。

**命题 86.1（次数的扭转识别）。** $E^{\otimes n}$ 与标准右模 $\mathcal A$ 酉同构，识别后的左作用为左乘 $\beta^{-n}(a)$。

**证明。** $n=0,1$ 由定义成立。假设第 $n$ 层已识别，则定义
$$
W:E\otimes_{\mathcal A}E^{\otimes n}\to\mathcal A,\qquad
W(x\otimes y)=\beta^{-n}(x)y.
$$
它尊重平衡关系，因为 $W(xb\otimes y)=\beta^{-n}(x)\beta^{-n}(b)y=W(x\otimes\varphi_n(b)y)$。右内积的计算为
$$
\langle W(x\otimes y),W(x'\otimes y')\rangle
=y^*\beta^{-n}(x^*x')y',
$$
正是内张量积内积。故对有限和保持半内积，通过零范数商延拓为等距右模映射，且 $W(1\otimes y)=y$ 保证满射。左作用 $\varphi(a)x=\beta^{-1}(a)x$ 在此识别下变为 $\beta^{-n}(\beta^{-1}(a)x)y=\beta^{-(n+1)}(a)W(x\otimes y)$。归纳得到所述结论。

于是 Fock 模识别为从次数 $0$ 起的标准无限列模 $H_{\mathcal A}$。基础代数与产生元 $S=T_1$ 的作用分别为
$$
D_\beta(a)(x_n)_{n\ge0}=(\beta^{-n}(a)x_n)_{n\ge0},\qquad
S(x_0,x_1,\ldots)=(0,x_0,x_1,\ldots).
$$
因为每个 $t(x)$ 由 $t(1)\pi$ 生成（由右模性 $T_x=T_1\pi_\infty(x)$），所以具体代数由 $D_\beta(\mathcal A)$ 和 $S$ 生成。逐坐标计算
$$
S D_\beta(a)=D_\beta(\beta(a))S,\qquad
S^*S=1,\qquad SS^*=1-P_0.
$$
这里在真空位的两边均为零，所以第一条等式即使在未取商的单边空间上也准确成立。

## 86.2　模紧核与整数群交叉积

**定理 86.2（自同构的 Toeplitz 扩张）。** 有短正合列
$$
0\longrightarrow\mathcal K(H_{\mathcal A})
\longrightarrow C^*(D_\beta(\mathcal A),S)
\longrightarrow \mathcal A\rtimes_\beta\mathbb Z
\longrightarrow0 .
$$
商中基础代数的像与其规范包含一致，$S$ 的像是实现自同构 $\beta$ 的酉元。整数群为 Følner 群，因此右端也可以理解为约化交叉积。

**证明。** 由单向量框架和定理 81.2，中间代数包含全部模紧算子且它们正好是真空投影生成的闭理想。于是取商给自然短正合列，问题在于识别该商。

因 $S^*S=1$、$SS^*=1-P_0$，商中 $\bar S$ 为酉。上面的协变关系变为 $\bar S\overline D_\beta(a)\bar S^*=\overline D_\beta(\beta(a))$。这正是整数群自同构协变表示的关系。

为证明这也给出普遍性质，取任意含幺协变表示 $(\pi,U)$，$U$ 为酉且 $U\pi(a)U^*=\pi(\beta(a))$。令 $t(x)=U\pi(x)$，则
$$
t(x)^*t(y)=\pi(x^*y),\qquad
t(x)\pi(a)=t(xa).
$$
左作用满足
$$
\pi(a)t(x)=\pi(a)U\pi(x)=U\pi(\beta^{-1}(a)x)=t(\varphi(a)x),
$$
而有限框架协变关系为 $t(1)t(1)^*=UU^*=1$。因此协变表示产生第八十三章的普遍对应代数表示。反过来每份该对应模的协变表示中 $t(1)$ 由单向量框架为酉，且协变方程反推出整数群关系。两份普遍性质在生成元上相互逆转，所以 $\mathcal O(E)$ 同构于全交叉积。推论 83.4 将 $\mathcal O(E)$ 与具体 Fock 商识别，结论成立。第六十七章已证明 Følner 群作用的全与约化交叉积相等；$\mathbb Z$ 的区间为 Følner 窗口。

这里正合列的核是模紧代数，而非仅指有限秩一和；其范数闭包包含所有有限坐标矩阵的范数极限。基础代数可通过商中的像忠实地恢复，因为第八十二章的结论适用，且每层 $\beta^{-n}$ 保持范数。

## 86.3　左右切割如何产生有限缺陷

在两边无限列模
$$
H_{\mathcal A}^{\mathbb Z}
=\left\{(x_n)_{n\in\mathbb Z}: \sum_{n\in\mathbb Z}x_n^*x_n
\text{ 按有限子集范数收敛}\right\}
$$
上定义 $D_\beta^{\mathbb Z}(a)$ 逐坐标左乘 $\beta^{-n}(a)$，以及双边移位 $U(x)_n=x_{n-1}$。以任意双射 $\mathbb N\to\mathbb Z$ 重排标准模即可得到这个模的完备性；有限支撑列稠密，有限正和的范数收敛条件与枚举无关。

$U$ 为酉，满足 $UD_\beta^{\mathbb Z}(a)U^*=D_\beta^{\mathbb Z}(\beta(a))$。令 $P$ 投影到 $n\ge0$ 上的列模。它与每个 $D_\beta^{\mathbb Z}(a)$ 交换。将 $P H_{\mathcal A}^{\mathbb Z}$ 识别为单边标准模，则 $PUP$ 在此上为 $S$，$PU^{-1}P$ 为 $S^*$。

**命题 86.3（有限傅里叶和的压缩缺陷）。** 若 $X=\sum_{k\in F}D_\beta^{\mathbb Z}(a_k)U^k$ 与 $Y=\sum_{\ell\in G}D_\beta^{\mathbb Z}(b_\ell)U^\ell$ 是有限和，则 $PXP,PYP$（限制到 $P$ 的值域）属于中间 Toeplitz 代数，而且
$$
PXY P-PX PYP
=PX(1-P)YP
$$
是模紧算子，事实上只经过有限坐标。

**证明。** 对 $k\ge0$，$PU^kP$ 限制后恰为 $S^k$；对 $k<0$，为 $(S^*)^{-k}$。因为 $P$ 与对角系数交换，所有压缩单项式都属于 Toeplitz 代数。缺陷恒等式直接由插入 $1=P+(1-P)$ 得出。对每一项 $(1-P)D_\beta^{\mathbb Z}(b_\ell)U^\ell P$，若 $\ell\ge0$，从非负位置平移后仍非负，这一项为零。若 $\ell=-m<0$，只有原位置在 $0,\ldots,m-1$ 的输入才被送往负位置；对角乘法不改变支撑。有限的 $\ell$ 只涉及有限个输入位置。因此 $(1-P)YP$ 在限制到单边输入后右因子为某个有限坐标投影 $P_{\le N}$。于是整个缺陷等于自身右乘该投影。它是可伴随算子乘一个有限坐标模紧投影，故模紧。这里所说有限坐标不意味着在基础代数无限维时具有有限复维像。

对应的商映射让压缩在有限傅里叶和上真正保持乘法，尽管原压缩一般不保持乘法。这个计算把“双边群作用”与“单边缺陷”之间的联系落实在有限坐标上，而不是把两个表示的算子逐项当成同一算子。

## 习题

[查看本章题解](SOLUTIONS.md#第八十六章)

<div data-mb-exercise="ch86-ex01">

**练习 86.1（第二层的扭转作用）。** 对 $\xi,\eta\in E$，写出 $\xi\otimes\eta$ 在 $E^{\otimes2}\cong\mathcal A$ 下对应的元素，并核对左作用在此识别下为 $\beta^{-2}$。

</div>

<div data-mb-exercise="ch86-ex02">

**练习 86.2（左乘系数不能随意移过移位）。** 在单边 Fock 模上证明 $S^*D_\beta(a)=D_\beta(\beta^{-1}(a))S^*$，并计算 $S^*D_\beta(a)S$ 和 $SD_\beta(a)S^*$。

</div>

<div data-mb-exercise="ch86-ex03">

**练习 86.3（真空生成的矩阵块）。** 对 $n,m\ge0$ 和 $a\in\mathcal A$，计算 $S^n D_\beta(a)P_0(S^*)^m$ 的作用，并说明它恰是标准列模的一个单项矩阵算子。

</div>

<div data-mb-exercise="ch86-ex04">

**练习 86.4（反向移位的压缩缺陷）。** 在两边列模中取 $X=U$、$Y=U^{-1}$，计算 $PXY P-PX PYP$ 在单边列模上的作用。交换 $X,Y$ 后缺陷是多少？

</div>

<div data-mb-exercise="ch86-ex05">

**练习 86.5（自同构为恒等）。** 当 $\beta=\operatorname{id}$ 时，描述 $D_\beta(a)$、$S$ 及商中的协变关系。证明其全交叉积与最大张量积 $\mathcal A\otimes_{\max} C(\mathbb T)$ 同构，可使用最大张量积的交换表示普遍性质。

</div>
