# 第二十七章　A-hat 类、Todd 类与复自旋曲面的符号整性

第二十五章的 Todd 类和 Riemann–Roch 公式把全纯 Euler 特征写成复切丛的特征数。对于具有自旋结构的实定向流形，另一组由 Pontryagin 类组成的乘法特征类，即 A-hat 类，可以计算自旋 Dirac 算子的指数。复流形的实化使这两类之间有一个直接的形式恒等式；当典范线丛具有全纯平方根时，该恒等式把 A-hat 数变成一个具体的全纯 Euler 特征。本章先证明特征幂级数关系，再在复曲面上结合 Serre 对偶的反对称配对，导出比单纯整数指数条件更强的符号整除性质，同时明确其成立的几何假设。

## 27.1　从 Pontryagin 根定义 A-hat 类

设 $V$ 为实向量丛，按 Pontryagin 类的分裂记号引入形式变量 $y_i$，满足
$$
p(V)=\prod_i(1+y_i).
$$
这里每个 $y_i$ 的上同调次数为四，可在形式根层写成 $y_i=x_i^2$。定义乘法特征类
$$
\widehat A(V)=\prod_i \frac{x_i/2}{\sinh(x_i/2)}.
\tag{27.1}
$$
因幂级数 $A(x)=(x/2)/\sinh(x/2)$ 为偶函数且常数项一，乘积可按 $y_i$ 的对称多项式写为 Pontryagin 类的有理多项式，不依赖形式平方根的符号。

**命题 27.1（A-hat 的低次项）。** 按普通上同调次数 $4,8$ 分别有
$$
\widehat A_4(V)=-\frac{p_1(V)}{24},\qquad
\widehat A_8(V)=\frac{7p_1(V)^2-4p_2(V)}{5760}.
\tag{27.2}
$$

**证明。** 展开双曲正弦
$$
\frac{\sinh(x/2)}{x/2}=1+\frac{x^2}{24}+\frac{x^4}{1920}+\cdots.
$$
取形式逆得到
$$
A(x)=1-\frac{x^2}{24}+\frac{7x^4}{5760}+\cdots.
$$
将根的平方记为 $y_i$，故所有一次 $y_i$ 项的和为 $-p_1/24$。二次 $y_i$ 项由一个根的二次贡献与两个不同根的一次贡献：
$$
\frac7{5760}\sum_i y_i^2+\frac1{576}\sum_{i<j}y_iy_j
=\frac{7(p_1^2-2p_2)+10p_2}{5760}.
$$
即得到第二式。证毕。

作为乘法特征类，$\widehat A(V\oplus W)=\widehat A(V)\widehat A(W)$，理由是直和的形式 Pontryagin 根列表合并（在有理系数下按 Pontryagin 乘法律使用）。

## 27.2　Todd 类与 A-hat 类的恒等式

对复向量丛 $E$，记其实化为 $E_{\mathbb R}$。若复 Chern 根为 $x_i$，则其有理 Pontryagin 类的根平方为 $x_i^2$，即
$$
p(E_{\mathbb R})=\prod_i(1+x_i^2).
$$
这也可从第九章的实丛复化、复丛及其共轭的 Chern 根关系直接得到。

**定理 27.2（Todd 与 A-hat 的关系）。** 对任意复向量丛，
$$
\operatorname{td}(E)=e^{c_1(E)/2}\widehat A(E_{\mathbb R}).
\tag{27.3}
$$

**证明。** 对单根计算
$$
\frac{x}{1-e^{-x}}
=e^{x/2}\frac{x}{e^{x/2}-e^{-x/2}}
=e^{x/2}\frac{x/2}{\sinh(x/2)}.
$$
这是常数项非零的形式幂级数恒等式。对所有根相乘，指数因子为 $e^{\sum_i x_i/2}=e^{c_1(E)/2}$，其余因子正是 (27.1)。再由分裂原理下降至原空间，得到恒等式。证毕。

特别地，若 $X$ 为光滑复射影簇、典范线丛 $K_X$ 存在全纯平方根 $L$（即 $L^{\otimes2}\cong K_X$），则 $2c_1(L)=-c_1(T_X)$。取有理系数后可除以二，因此 HRR 的被积项为
$$
\operatorname{ch}(L)\operatorname{td}(T_X)
=e^{-c_1(T_X)/2}\operatorname{td}(T_X)
=\widehat A(T_{X,\mathbb R}).
\tag{27.4}
$$

**推论 27.3（全纯平方根与 A-hat 数）。** 在上述假设下，
$$
\chi(X,L)=\int_X\widehat A(T_{X,\mathbb R}).
\tag{27.5}
$$
若 $X$ 的复维数为奇数，则此数为零。

**证明。** 对 $L$ 应用第二十五章明确作为外部定理的 HRR，结合 (27.4) 即得。A-hat 类只含上同调次数四的整数倍的项；若复维数为奇数，基本类的实维数为 $4j+2$，所以相应顶次数项为零，积分为零。证毕。

存在全纯平方根的假设比仅有实向量丛的自旋条件更直接：本章不从一般实自旋结构无条件推导全纯线丛平方根，而是明确要求这个全纯几何数据。

## 27.3　曲面符号的整除条件

取 $X$ 为光滑连通复射影曲面，$L^{\otimes2}\cong K_X$。由 (27.2) 与 (27.5)，
$$
\chi(X,L)=-\frac1{24}\int_Xp_1(T_{X,\mathbb R}).
\tag{27.6}
$$
第二十一章的四维 Hirzebruch 符号公式给 $\int_Xp_1=3\sigma(X)$，其中 $\sigma(X)$ 为复取向下的交形式符号。因此
$$
\chi(X,L)=-\frac{\sigma(X)}8.
\tag{27.7}
$$
这已经说明符号是八的倍数。利用平方根与 Serre 对偶，还可推出十六的整除条件。

**定理 27.4（全纯半典范丛的偶指数）。** 若光滑复射影曲面 $X$ 存在全纯 $L$ 满足 $L^{\otimes2}\cong K_X$，则 $\chi(X,L)$ 为偶数，故
$$
\sigma(X)\in16\mathbb Z.
\tag{27.8}
$$

**证明。** 使用经典 Serre 对偶定理作为外部输入：光滑射影复曲面上，层杯积与迹映射给完美配对
$$
H^j(X,L)\times H^{2-j}(X,K_X\otimes L^{-1})\to
H^2(X,K_X)\xrightarrow{\mathrm{Tr}}\mathbb C.
\tag{27.9}
$$
给定 $L^{\otimes2}\cong K_X$，第二因子自然识别为 $H^{2-j}(X,L)$。当 $j=0$ 时，完美配对给 $h^0(L)=h^2(L)$。当 $j=1$ 时，同一配对在 $H^1(X,L)$ 上交替：层上同调杯积具有分次交换符号 $(-1)^{1\cdot1}=-1$，而线丛张量乘法 $L\otimes L\to K_X$ 对两因子对称，故交换两个一次类会把迹配对取负。在复数域上，反对称意味着每个向量与自身配对零，且完美性使配对非退化。有限维复向量空间上非退化交替双线性形式要求维数为偶数：若空间非零，选取配对非零的两个向量，它们张成非退化二维子空间，再分解到其正交补并归纳。因此 $h^1(L)$ 为偶数。于是
$$
\chi(X,L)=2h^0(L)-h^1(L)\in2\mathbb Z.
$$
由 (27.7) 推出 $\sigma(X)=-8\chi(X,L)$ 是十六的倍数。证毕。

这是在具有全纯典范平方根的复射影曲面上的证明。一般光滑闭实自旋四流形的 Rokhlin 符号整除定理更广；本章没有把上述全纯几何论证宣称为它的一般证明。

## 27.4　两个复曲面的对照

**例 27.5（双射影直线）。** 对 $X=\mathbb{CP}^1\times\mathbb{CP}^1$，典范丛为 $\mathcal O(-2,-2)$，平方根是 $L=\mathcal O(-1,-1)$。第二十六章给 $\chi(X,L)=(1-1)(1-1)=0$，故 $\int\widehat A=0$、$\sigma(X)=0$。同一结果可由 $p_1=c_1^2-2c_2$ 验证，因为 $c_1^2=8,c_2=4$（均指积分），所以 $p_1[X]=0$。

**例 27.6（光滑四次曲面）。** 对 $\mathbb{CP}^3$ 中光滑四次超曲面，法丛与射影典范丛的伴随公式给 $K_X\cong\mathcal O_X(4-4)\cong\mathcal O_X$（该公式亦可从全纯切丛正合列取行列式得到）。故取 $L=\mathcal O_X$。第二十六章得到 $\chi(\mathcal O_X)=2$，于是 A-hat 数为二、符号为 $-16$。用 Chern 数交叉核对：$c_1=0$、$c_2[X]=24$，所以 $p_1[X]=-48$，符号公式给 $-16$。这里偶指数和十六的整除恰好达到一个非零的最小量级。

相比之下，$\mathbb{CP}^2$ 的典范丛为 $\mathcal O(-3)$，在整数上同调中其第一 Chern 类为 $-3h$，没有二分整数类，故不存在全纯典范平方根。其符号为一，不满足 (27.8) 的条件，也不产生矛盾。

## 习题

<div data-mb-exercise="ch27-ex01" data-mb-answer="ch27-ex01-answer">

**习题 27.1。** 对复线丛 $L$ 的实化，设 $c_1(L)=x$。计算其 A-hat 类到普通上同调次数八，并核对 (27.3) 的一次和二次根次数部分。

</div>

<div data-mb-exercise="ch27-ex02" data-mb-answer="ch27-ex02-answer">

**习题 27.2。** 若复射影曲面的 $p_1[X]=-96$，且存在全纯半典范线丛 $L$，计算 $\chi(X,L)$ 和 $\sigma(X)$。

</div>

<div data-mb-exercise="ch27-ex03" data-mb-answer="ch27-ex03-answer">

**习题 27.3。** 设某光滑复射影曲面有 $K_X=L^2$，且 $h^0(L)=3$、$h^1(L)=4$，利用 Serre 对偶计算其 $\chi(X,L)$ 与符号。

</div>

<div data-mb-exercise="ch27-ex04" data-mb-answer="ch27-ex04-answer">

**习题 27.4。** 若某三维光滑复射影簇具有全纯半典范线丛，利用 (27.5) 证明其半典范线丛的全纯 Euler 特征必为零。

</div>

<div data-mb-exercise="ch27-ex05" data-mb-answer="ch27-ex05-answer">

**习题 27.5。** 设 $\mathbb{CP}^3$ 中一个光滑六次曲面的典范线丛为 $\mathcal O_X(2)$。利用第二十六章曲面公式和 (27.7)，计算其半典范丛 $\mathcal O_X(1)$ 的全纯 Euler 特征与符号。

</div>

[查看本章题解](SOLUTIONS.md#第二十七章)
