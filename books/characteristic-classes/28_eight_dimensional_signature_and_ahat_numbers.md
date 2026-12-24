# 第二十八章　八维符号公式与 A-hat 特征数

上一章利用 A-hat 类与 Todd 类的关系，在有全纯半典范平方根的复曲面上把四维符号的整除性化为全纯 Euler 特征的偶性。实维数八时，首两个 Pontryagin 数都会进入符号与自旋 Dirac 指数，因此可以用两种不同的乘法特征多项式共同限制八维特征数。我们将先从 $L$ 类的形式幂级数推导八维公式，明确引用 Hirzebruch 符号定理及自旋 Dirac 指数定理，而后解出对应的整系数线性关系并用射影空间与曲面乘积作检验。这样能分辨哪些数值限制来自取向、哪些必须依赖自旋条件。

## 28.1　Hirzebruch L 类的展开

对于实向量丛 $V$，继续以形式变量 $y_i=x_i^2$ 表示 Pontryagin 根。定义乘法特征类
$$
L(V)=\prod_i\frac{x_i}{\tanh x_i}
=\prod_i\left(1+\frac{x_i^2}{3}-\frac{x_i^4}{45}+\cdots\right).
\tag{28.1}
$$
由于该幂级数为偶函数，乘积是 $y_i$ 的对称幂级数，故定义为有理 Pontryagin 多项式。

**命题 28.1（四维与八维 L 类）。**
$$
L_4(V)=\frac{p_1(V)}3,\qquad
L_8(V)=\frac{7p_2(V)-p_1(V)^2}{45}.
\tag{28.2}
$$

**证明。** 单根公式来自
$$
\frac{x}{\tanh x}
=\frac{x\cosh x}{\sinh x}
=\frac{1+x^2/2+x^4/24+\cdots}
{1+x^2/6+x^4/120+\cdots}
=1+\frac{x^2}3-\frac{x^4}{45}+\cdots .
$$
因此一次 $y_i$ 项给 $p_1/3$，二次 $y_i$ 项给
$$
-\frac1{45}\sum_i y_i^2+\frac19\sum_{i<j}y_i y_j
=\frac{-p_1^2+2p_2+5p_2}{45}
$$
即得第二式。证毕。

实向量丛的直和满足 $L(V\oplus W)=L(V)L(W)$，由根列表的合并直接得到。它和 A-hat 类同为 Pontryagin 多项式，但系数不同，分别对应不同的拓扑或解析不变量。

## 28.2　两个外部指数定理

**外部定理 28.2（Hirzebruch 符号定理）。** 若 $M$ 为闭的光滑定向实 $4k$ 维流形，$\sigma(M)$ 为中间次数上同调实交形式的符号，则
$$
\sigma(M)=\int_M L(TM).
\tag{28.3}
$$
该定理在第二十一章已用于四维情形，本章用其一般形式作为外部输入。

**外部定理 28.3（自旋 Dirac 指数定理）。** 若 $M$ 为闭的偶维光滑自旋流形，取其自旋结构与任意 Riemann 度量，手征自旋 Dirac 算子为 Fredholm 算子，其复指标为
$$
\operatorname{ind}_{\mathbb C}D^+=\int_M\widehat A(TM).
\tag{28.4}
$$
因此在自旋假设下，右侧 A-hat 数为整数。这是 Atiyah–Singer 指数定理的自旋 Dirac 特例；这里明确使用该经典定理，而不尝试从 A-hat 幂级数直接证明指标定理。

当实维数为八时，记两个 Pontryagin 数
$$
P=\int_Mp_1(TM)^2,\qquad Q=\int_Mp_2(TM).
$$
对任何定向闭八维流形，(28.2)、(28.3) 给
$$
7Q-P=45\sigma(M).
\tag{28.5}
$$
如果进一步自旋，则 (27.2)、(28.4) 给
$$
7P-4Q=5760A,\qquad
A=\int_M\widehat A(TM)\in\mathbb Z.
\tag{28.6}
$$

## 28.3　八维 Pontryagin 数的线性整性条件

**定理 28.4（自旋八维两个 Pontryagin 数）。** 对闭光滑自旋八维流形，
$$
P=896A+4\sigma(M),\qquad
Q=128A+7\sigma(M),
\tag{28.7}
$$
其中 $A=\operatorname{ind}_{\mathbb C}D^+$ 及 $\sigma(M)$ 均为整数。

**证明。** 由 (28.5) 得 $Q=(P+45\sigma)/7$。代入 (28.6) 后，
$$
7P-\frac{4(P+45\sigma)}7=5760A.
$$
乘七得 $45P-180\sigma=40320A$，因此 $P=896A+4\sigma$。再代入前式得
$$
Q=(896A+49\sigma)/7=128A+7\sigma.
$$
所以两式成立。整性来自符号与外部指标定理，并非仅由代数消元获得。证毕。

特别地，$P$ 被四整除；且 $P-4\sigma$ 被 $896$ 整除、$Q-7\sigma$ 被 $128$ 整除。这些为自旋十分有用的必要条件。但本章没有声称所有满足 (28.7) 的整数对都由给定类型的光滑自旋八维流形实现；实现问题还涉及配边及其他约束。

## 28.4　射影空间：定向条件不等于自旋条件

对 $\mathbb{CP}^n$，取 $h=c_1(\mathcal O(1))$。实化射影 Euler 正合列给稳定实切丛等价于若干底层实二平面线丛，于是
$$
p(T\mathbb{CP}^n)=(1+h^2)^{n+1}
$$
在上同调环截断意义下成立。

**例 28.5（$\mathbb{CP}^4$）。** 对该定向实八维空间，$p_1=5h^2,p_2=10h^4$，且 $\int h^4=1$，故 $P=25,Q=10$。由 (28.5)
$$
\sigma(\mathbb{CP}^4)=\frac{70-25}{45}=1,
$$
与中间次数 $H^4$ 由 $h^2$ 生成、其自交为一吻合。但 A-hat 数为
$$
\frac{7\cdot25-4\cdot10}{5760}=\frac3{128},
$$
不是整数。由复丛实化的第二 Stiefel–Whitney 类满足 $w_2\equiv c_1\bmod2$，且该空间 $c_1=5h$，故 $w_2\ne0$，并非自旋流形。指标定理 (28.4) 在这里不能应用；非整数结果恰与自旋条件的缺失相容。这也说明不能把定向流形的符号定理扩张成无自旋条件的 A-hat 整性断言。

## 28.5　四维乘积的交叉核对

**命题 28.6（乘积的两个特征数）。** 设 $M,N$ 为闭定向实四维流形，取 $X=M\times N$ 的乘积取向。若
$$
a=\int_Mp_1(TM),\qquad b=\int_Np_1(TN),
$$
则八维 Pontryagin 数满足
$$
P(X)=2ab,\qquad Q(X)=ab.
\tag{28.8}
$$

**证明。** 乘积切丛为 $TM,TN$ 的外拉回直和。各因子四维，故 $p_2(TM)$、$p_2(TN)$ 及各自 $p_1^2$ 都因次数过高而为零；乘积中
$$
p_1(TX)=\pi_M^*p_1(TM)+\pi_N^*p_1(TN),
\quad
p_2(TX)=\pi_M^*p_1(TM)\,\pi_N^*p_1(TN).
$$
平方第一式只留交叉项两倍，再评价于乘积基本类，得到 (28.8)。证毕。

由此带入 (28.5) 与 (28.6) 的特征数多项式（后者即使非自旋仍定义有理 A-hat 数，只是不能推断整数指标），得到
$$
\sigma(M\times N)=\frac{ab}{9}=\sigma(M)\sigma(N),
\qquad
\widehat A[M\times N]=\frac{ab}{576}=\widehat A[M]\widehat A[N].
\tag{28.9}
$$
第一式也反映符号乘法律，第二式符合乘法特征类的定义。

**例 28.7（两个四次 K3 曲面的乘积）。** 上一章已算光滑四次曲面 $S$ 的 $p_1[S]=-48$、$\sigma(S)=-16$、$\widehat A[S]=2$。它的 $c_1=0$，故底层实流形 $w_2=0$；在复取向下可取自旋结构。乘积 $X=S\times S$ 的切丛第二 Stiefel–Whitney 类亦为零（直和公式且两因子定向），故为自旋八维流形。由 (28.8)
$$
P=2(-48)^2=4608,\qquad Q=(-48)^2=2304.
$$
再由 (28.9) 得 $A=4,\sigma=256$。代入 (28.7) 得 $896\cdot4+4\cdot256=4608$、$128\cdot4+7\cdot256=2304$，独立相符。这一计算同时核对了八维 L 类、A-hat 类及乘积特征数的归一化。

## 习题

<div data-mb-exercise="ch28-ex01" data-mb-answer="ch28-ex01-answer">

**习题 28.1。** 若形式 Pontryagin 根平方为 $y_1,y_2$，直接展开 L 类的二次 $y$ 部分，并核对 (28.2)。

</div>

<div data-mb-exercise="ch28-ex02" data-mb-answer="ch28-ex02-answer">

**习题 28.2。** 若闭自旋八维流形的符号为 $16$、A-hat 数为 $2$，由 (28.7) 求 $P,Q$，再代入两条指数公式核对。

</div>

<div data-mb-exercise="ch28-ex03" data-mb-answer="ch28-ex03-answer">

**习题 28.3。** 对 $\mathbb{CP}^2\times\mathbb{CP}^2$，已知两个因子的 $p_1$ 数均为三。计算乘积的 $P,Q,\sigma$ 和有理 A-hat 数，说明为何 A-hat 数不必为整数。

</div>

<div data-mb-exercise="ch28-ex04" data-mb-answer="ch28-ex04-answer">

**习题 28.4。** 假设某闭定向八维流形满足 $P=25,Q=10$。利用两条特征数公式说明它不能是自旋流形，无须知道它的具体几何模型。

</div>

<div data-mb-exercise="ch28-ex05" data-mb-answer="ch28-ex05-answer">

**习题 28.5。** 若闭自旋八维流形的 A-hat 数为零，证明 $P=4\sigma,Q=7\sigma$。如果其符号亦为零，两个 Pontryagin 数如何？是否能仅凭此推出流形可缩？

</div>

[查看本章题解](SOLUTIONS.md#第二十八章)
