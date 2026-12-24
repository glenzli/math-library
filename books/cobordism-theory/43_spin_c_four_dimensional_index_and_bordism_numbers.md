# 第四十三章　Spin^c 四维流形的行列式平方和签名怎样留下两个配边整数

自旋四维流形的 Dirac 指数已在第四十一章联系到签名的十六整除性。若只有 Spin^c 结构，不再要求行列式线丛平凡，指数公式会多出这个线丛的首 Chern 类平方。它产生一个新的整数条件，允许复射影平面等非自旋流形，却仍使交数格的签名与某些整数特征向量的平方受到严格约束。本章将从经典指数公式计算这一读数，并证明签名和 Spin^c 指数一起给配边群的一份满射整数坐标，同时明确区分这一结论与尚未证明的完整配边分类。

## 43.1 Spin^c Dirac 指数的四维部分

设 $X$ 为闭光滑定向四维流形，$TX$ 带有 Spin^c 结构 $\mathfrak s$，其行列式线丛 $L$ 的首 Chern 类为 $c=c_1(L)\in H^2(X;\mathbb Z)$。配上黎曼度量和行列式线丛的单位联络，可构造正负半自旋子丛及 Dirac 算子 $D_{\mathfrak s}^+:S^+\to S^-$。其指标定义为复数维数差 $\operatorname{ind}D_{\mathfrak s}^+=\dim_{\mathbb C}\ker D^+-\dim_{\mathbb C}\ker D^-$，其中 $D^-$ 是形式伴随。椭圆性及紧性保证指标有限且为整数。

本节明示采用经典 Atiyah–Singer Spin^c Dirac 指数公式，以及第四十一章已经使用的四维 Hirzebruch 签名公式。前者在闭偶维 Spin^c 流形上为

$$
\operatorname{ind}D_{\mathfrak s}^+
=\left\langle e^{c/2}\widehat A(TX),[X]\right\rangle .
$$

现在仅提取四维项：$e^{c/2}=1+c/2+c^2/8+\cdots$，而 $\widehat A(TX)=1-p_1(TX)/24+\cdots$，后一表达式无二阶项。故

$$
\operatorname{ind}D_{\mathfrak s}^+
=\left\langle\frac{c^2}{8}-\frac{p_1(TX)}{24},[X]\right\rangle .
$$

由签名公式 $\langle p_1(TX),[X]\rangle=3\sigma(X)$，得到精确的整数公式

$$
\boxed{\operatorname{ind}D_{\mathfrak s}^+
=\frac{\langle c^2,[X]\rangle-\sigma(X)}8.}
\tag{43.1}
$$

这里 $c^2$ 表示整数上同调的杯积，不是 $c$ 的几何长度。常系数联络或度量虽然影响具体核的维数，却不改变 (43.1) 的指数。

第四十一章的 Spin 情形对应 $c=0$，于是指数为 $-\sigma/8$；由于真正 Spin 半自旋 Dirac 算子在四维还有四元数结构，使复指标为偶数，才进一步得到 $\sigma\equiv0\bmod16$。一般 Spin^c 算子附有非平凡行列式线丛，不能简单沿用该偶性结论。

## 43.2 特征向量的平方模八

由[上一章](42_spin_c_lifts_determinant_lines_and_line_twists.md)的提升判据，$c\bmod2=w_2(TX)$。在自由整数格 $H^2(X;\mathbb Z)/\mathrm{tors}$ 上取交数形式

$$
Q(x,y)=\langle x\smile y,[X]\rangle.
$$

其为整数幺模对称格（由 Poincaré 对偶性和去除挠元得到）。整数类的模二约化记为 $\bar x$；采用第四十章的曲面交数 Wu 关系，在定向四维情形给

$$
\langle \bar x^2,[X]_2\rangle
=\langle w_2(TX)\smile\bar x,[X]_2\rangle .
$$

故对每个整数 $x$ 有

$$
Q(x,x)\equiv Q(c,x)\bmod2 .
\tag{43.2}
$$

这样的 $c$ 在自由交格中称为特征向量。式 (43.1) 的指标为整数意味着

$$
\boxed{Q(c,c)\equiv\sigma(Q)\bmod8.}
\tag{43.3}
$$

这给出了从 Spin^c 结构获得的特征向量平方同余。更一般的纯代数幺模格有 Van der Blij 特征向量同余定理；本章的论证用四维 Spin^c 流形的指标公式，只覆盖这种来源的格与整数提升，不伪称给出任意抽象幺模格的纯代数证明。若底流形有二挠上同调，也须注意自由交格上的特征条件不自动记录全部模二上同调信息，提升判据仍应使用完整的 $w_2(TX)$。

## 43.3 扭转改变指数多少

依定理 42.3，将结构用首 Chern 类 $a$ 的线丛扭转，行列式首 Chern 类变为 $c+2a$。由 (43.1) 展开，

$$
\begin{aligned}
\operatorname{ind}D_{\mathfrak s\otimes F}^+
-\operatorname{ind}D_{\mathfrak s}^+
&=\frac{Q(c+2a,c+2a)-Q(c,c)}8\\
&=\frac{Q(c,a)+Q(a,a)}2 .
\end{aligned}
\tag{43.4}
$$

右侧的整性不必再借一次指标定理：由 (43.2)，$Q(c,a)\equiv Q(a,a)\bmod2$，所以和为偶数。如果 $a$ 为挠元，它与任何整数类的交数为零（整数顶维评价中没有挠元），故指数改变量为零。特别上一章的 $\mathbb RP^3\times S^1$ 例子中不同的二挠扭转结构，指标和行列式平方读数都不能区分。

在具体的非自旋四维流形中这个公式尤其简单。复射影平面的超平面生成元记 $h$，$Q(h,h)=1$，$\sigma=1$。行列式首 Chern 类为 $c=(2k+1)h$ 的 Spin^c 结构具有指数

$$
\operatorname{ind}D_{\mathfrak s}^+
=\frac{(2k+1)^2-1}{8}=\frac{k(k+1)}2 .
\tag{43.5}
$$

取 $c=h$ 或 $-h$ 时指数为零，$c=3h$ 或 $-3h$ 时为一；后者已经说明一般 Spin^c 指数不必为偶数。若换为 $c=5h$，指数三，符合用一条首 Chern 类 $h$ 的线丛扭转 $3h$ 时由 (43.4) 增加 $(3+1)/2=2$。

对 $\mathbb P^1\times\mathbb P^1$，记两因子生成元 $x,y$，有 $x^2=y^2=0,\langle xy,[X]\rangle=1$，交格为双曲平面且签名零。复切丛 Chern 类第一项为 $2x+2y$，所以 $w_2=0$，可选行列式 $2ax+2by$，其中 $a,b\in\mathbb Z$，每一个都满足提升判据。由于平方评价为 $8ab$，指标恰为 $ab$，它能遍及所有整数（取 $a=1$）。

## 43.4 配边读数：两个整数确实互相独立

定义四维 Spin^c 配边群，闭定向四维流形带切丛的 Spin^c 结构作为代表；若两份结构合成的有向边界来自带 Spin^c 结构的紧五维流形，则等价。边界的切丛结构用外法向平凡线作稳定约化。这一约化保持行列式线丛的限制，因为在群包含 $\operatorname{Spin}^c(4)\to\operatorname{Spin}^c(5)$ 上行列式字符仍为 $z^2$。

**定理 43.1。** 签名及 Spin^c 指标都是配边不变量，而且联合映射

$$
\Phi:\Omega^{\operatorname{Spin}^c}_4\longrightarrow\mathbb Z^2,\qquad
[X,\mathfrak s]\longmapsto\bigl(\sigma(X),\operatorname{ind}D_{\mathfrak s}^+\bigr)
\tag{43.6}
$$

是一个满射群同态。

**证明。** 若 $(X,\mathfrak s)$ 是带 Spin^c 结构五维流形 $W$ 的边界，行列式类 $c$ 延伸到 $W$，且 $p_1(TX)$ 为 $p_1(TW)$ 在 $X$ 上的限制，因为 $TW|_X=TX\oplus\mathbb R$。对任何 $\alpha\in H^4(W;\mathbb Z)$，其限制在有向边界基本类上的评价为零：包含映射 $j:X\to W$ 满足 $j_*[X]=j_*\partial[W,X]=0$，这是相对基本类和长正合列的性质。因此 $\langle c^2,[X]\rangle=0$ 以及 $\langle p_1(TX),[X]\rangle=0$。由签名与指标公式两整数均消失。两读数关于不交并相加，故定义配边群同态。

为说明满射，在复射影平面取行列式 $h$，由 (43.5) 得读数 $(1,0)$；在同一平面取行列式 $3h$，得读数 $(1,1)$。两份配边类的差给 $(0,1)$。这里负类由取向反转及相容反转的 Spin^c 结构给出：选一个固定反射改变定向标架，反射可提升为 Pin 群中的反射元，其共轭作用保持 Spin 子群；在 Spin^c 群上保留圆周坐标，因此定义取向反转的提升，行列式线丛保持不变。两个读数均因基本类反向而变号。由这两个标准基的像，$\Phi$ 满射。$\square$

同样可以取上一节的 $\mathbb P^1\times\mathbb P^1$、行列式类 $2x+2y$ 得读数 $(0,1)$，给独立的几何代表，而不需先用差类构成它。

定理 43.1 仅说明两类配边整数可同时任意取值，并构造了明确的代表。它甚至给出这两个整数方向的自由直和子群：取像分别为 $(1,0),(0,1)$ 的两份类，定义从 $\mathbb Z^2$ 到配边群的整数线性映射，其与 $\Phi$ 复合为恒等，这些类线性独立。但是从当前的特征数公式尚不能排除 $\ker\Phi$ 中的非平凡配边类；若要得出整个配边群恰等于 $\mathbb Z^2$，还需要证明这个核为零的额外分类输入。本章保持两者的逻辑边界。

## 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 设 Spin^c 四维流形的签名为 $-16$，行列式首 Chern 类平方评价为零，求指标。若它来自实际 Spin 结构，如何与第四十一章的偶指标条件核对？

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 在 $\mathbb P^2$ 上，分别求行列式 $7h$、$-5h$ 的 Spin^c 指标。若从 $3h$ 的结构用首 Chern 类 $2h$ 的线丛扭转，核对 (43.4) 的指数差。

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 在 $\mathbb P^1\times\mathbb P^1$ 上取行列式 $4x-6y$，求其平方评价、签名和 Spin^c 指标。说明负指数是否与定义矛盾。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 已知某 Spin^c 四维流形 $\sigma=5$，问以下行列式平方评价哪些能通过 (43.3) 的必要性检验：$1,5,13,17,21$；分别写出通过者的指标。

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 用上述复射影平面及反向的平面、双射影直积构造读数为 $(-3,4)$ 的 Spin^c 配边类。这个构造为什么不能证明所有具有同样读数的四维流形都与之配边？

</div>

[查看本章题解](SOLUTIONS.md#第四十三章)
