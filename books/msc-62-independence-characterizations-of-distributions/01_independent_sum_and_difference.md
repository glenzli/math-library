# 第一章　和与差同时独立时，原变量是什么分布

两台装置各给出一个彼此独立的读数。为了分别观察共同水平和装置之间的差异，可以把它们换成读数的和与差。每个原读数都出现在新的两个量中，但有时新量仍然独立。只计算协方差可以看出两台装置的方差必须相同，若要进一步找出它们的分布，则要把整组独立条件写进两个特征函数。

## 1.1　两组独立性约束同一个联合特征函数

设 $X,Y$ 为独立实随机变量，满足 $\mathbb E X^2,\mathbb E Y^2<\infty$。令 $S=X+Y$、$D=X-Y$，记 $f(t)=\mathbb E e^{itX}$、$g(t)=\mathbb E e^{itY}$。由原变量独立，
$$
\mathbb E e^{i(sS+tD)}=f(s+t)g(s-t).
$$
而若 $S,D$ 也独立，这个联合特征函数还必须等于边际特征函数的乘积。因此对所有 $s,t\in\mathbb R$，
$$
f(s+t)g(s-t)=f(s)g(s)f(t)g(-t).
\tag{1.1}
$$
从二阶矩也能直接看出 $\operatorname{Cov}(S,D)=\operatorname{Var}(X)-\operatorname{Var}(Y)$。若 $S,D$ 独立，这个协方差为零。但是方差相同的两个独立 $\{\pm1\}$ 等概率读数并不使和与差独立。比如这时 $S=D=0$ 不可能，而两个量各自为零的概率都是 $1/2$。式（1.1）保留了比协方差更多的信息。

## 1.2　在零点附近，对数的二阶导数必须常数

**定理 1.1（有限二阶矩下的 Kac–Bernstein 刻画）。** 在上述条件下，$X+Y$ 与 $X-Y$ 独立，当且仅当 $X,Y$ 都为正态变量，且方差相等。允许这个共同方差为零，此时两个变量均为常数。

**证明。** 先假定和与差独立。由于 $f(0)=g(0)=1$ 且 $f,g$ 连续，可以选 $\varepsilon>0$，使 $|u|<2\varepsilon$ 时，$f(u),g(u)$ 都在以 $1$ 为中心、半径 $1/2$ 的圆盘内。用该圆盘上的主对数定义 $F(u)=\operatorname{Log} f(u)$、$G(u)=\operatorname{Log} g(u)$。对实参数求导时，$|X|$ 与 $X^2$ 可积，支配收敛给出 $f'(u)=\mathbb E[iX e^{iuX}]$、$f''(u)=-\mathbb E[X^2e^{iuX}]$，且两式连续。$g$ 同理，所以两个局部对数均为 $C^2$。

当 $|s|,|t|<\varepsilon$，式（1.1）的两侧对应的对数和之差属于 $2\pi i\mathbb Z$。这个差在连通的开方格上连续，且在 $(0,0)$ 等于零，故处处为零。于是
$$
F(s+t)+G(s-t)=F(s)+G(s)+F(t)+G(-t).
\tag{1.2}
$$
分别对 $s,t$ 各求一次导数，得 $F''(s+t)-G''(s-t)=0$。给定独立变化的 $|u|,|v|<\varepsilon$，可取 $s=(u+v)/2,t=(u-v)/2$，它们满足开方格条件。于是 $F''(u)=G''(v)$，两边都等于同一个常数。

在零点，$F'(0)=f'(0)=i\mathbb E X$，且
$$
F''(0)=f''(0)-f'(0)^2=-\mathbb E X^2+(\mathbb E X)^2=-\operatorname{Var}(X).
$$
$G$ 也有相应公式。因而共同常数为 $-\sigma^2$，其中 $\sigma^2=\operatorname{Var}(X)=\operatorname{Var}(Y)$。积分并用 $F(0)=G(0)=0$，得到当 $|u|<\varepsilon$ 时
$$
f(u)=\exp(i\mu_Xu-\sigma^2u^2/2),\qquad
g(u)=\exp(i\mu_Yu-\sigma^2u^2/2),
\tag{1.3}
$$
其中 $\mu_X=\mathbb E X,\mu_Y=\mathbb E Y$。

局部结果可以用原来的乘积等式延拓。先在（1.1）取 $(s,t)=(r,r)$，再取 $(s,t)=(r,-r)$，并用特征函数在相反数处互为共轭，得到
$$
f(2r)=f(r)^2|g(r)|^2,\qquad
g(2r)=g(r)^2|f(r)|^2 .
\tag{1.4}
$$
式（1.3）右侧的两条正态特征函数也满足这对倍增关系，因为它们方差相同。对任意实数 $u$，取足够大的整数 $m$ 使 $|u/2^m|<\varepsilon$，从 $u/2^m$ 开始反复应用（1.4），得到（1.3）在 $u$ 处成立。最后使用特征函数唯一性，得到两个正态分布。这里调用的是实轴上分布的特征函数唯一性及正态特征函数公式。[唯一性定理](https://github.com/glenzli/math-library/blob/09bdec71f794a165d279f5097168fa8f7709b4d4/books/probability-and-statistics/10_de_moivre_laplace_from_characteristic_functions.md#L18) · [正态特征函数](https://github.com/glenzli/math-library/blob/09bdec71f794a165d279f5097168fa8f7709b4d4/books/probability-and-statistics/09_characteristic_functions_and_moments.md#L105)

反过来，若 $X,Y$ 独立正态且方差相同，那么 $(S,D)$ 联合正态。其协方差为零，故独立。共同方差为零的退化情况可直接用两个量均为常数得到同样结论。

## 1.3　倍增的作用是把局部结论传到远处

只得到（1.3）的局部等式时，证明还没有确定整个实轴上的特征函数。式（1.4）使每个实数点的值由一对更靠近零点的值决定，因而局部计算才足以给出分布。这个证明用到了有限二阶矩来求局部二阶导数。

**例题 1.2（不同单位的两个读数）。** 若将 $X$ 乘 $2$、将 $Y$ 乘 $3$ 后再作和差，改用 $X'=2X,Y'=3Y$ 即可逐项应用定理 1.1。若原变量独立且有有限二阶矩，则新和差独立会给出 $4\operatorname{Var}(X)=9\operatorname{Var}(Y)$，同时原变量各为正态。这里相同的是换算以后两个读数的方差。

[第二章](02_independent_sum_and_proportion.md)研究正读数的总和与第一项所占的份额，换用密度和 Jacobian 把另一个独立性条件写成函数方程。

## 习题

<div data-mb-exercise="independence-01-covariance">

**练习 1.1。** 设 $X,Y$ 独立，$X\sim N(1,4)$、$Y\sim N(-2,1)$。求 $S,D$ 的均值、方差及相关系数。再把 $Y$ 的方差改为 $4$，求新相关系数并判断此时是否独立。

</div>

<div data-mb-exercise="independence-01-rademacher">

**练习 1.2。** 设 $X,Y$ 是两个在 $-1,1$ 上分别等概率的独立变量。列出 $(S,D)$ 的取值及对应概率，证明两者不相关且不独立。

</div>

<div data-mb-exercise="independence-01-nonzero">

**练习 1.3。** 只假设 $X,Y$ 独立且 $S,D$ 独立。用（1.4）与特征函数在零点附近非零证明，$f,g$ 在所有实数点都非零。此题不假设二阶矩。

</div>

<div data-mb-exercise="independence-01-scaled">

**练习 1.4。** 设 $X,Y$ 独立且都有有限二阶矩，$a,b$ 是任意两个非零实数。给出 $aX+bY$ 与 $aX-bY$ 独立的充要条件。若 $a=-2,b=3$，且已知这两个变换后的量独立、$\operatorname{Var}(X)=9$，求 $\operatorname{Var}(Y)$。

</div>

<div data-mb-exercise="independence-01-input">

**练习 1.5。** 设 $U,V$ 独立且各自等概率取 $-1,1$，令 $X=(U+V)/2$、$Y=(U-V)/2$。证明 $X+Y$ 和 $X-Y$ 独立，随后判断 $X,Y$ 是否独立、是否不相关，以及它们是否为正态。

</div>
