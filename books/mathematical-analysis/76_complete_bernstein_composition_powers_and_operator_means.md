# 第七十六章　完全 Bernstein 函数的复合、幂与标量均值

借助 Stieltjes 与完全 Bernstein 函数的倒数对偶以及正积分闭性，本章证明完全 Bernstein 函数的复合闭性，并研究分数幂、加权几何均值和对数均值。所有讨论限于正实标量函数及其点态运算。

## 76.1　非负和、逐点极限与参数积分

第73章的完全 Bernstein 函数 $F$ 由非负积分表示

$$
F(t)=a+bt+\int_{(0,\infty)}\frac{t}{t+s}\,d\rho(s)
$$

刻画，或者等价地，$F(t)/t$ 为 Stieltjes 函数。由第74章的逐点闭性，若 $F_n$ 均为完全 Bernstein 函数，且对每个 $t>0$，$F_n(t)$ 趋于有限值 $F(t)$，则 $F(t)/t$ 是 Stieltjes 函数的点态极限，故 $F$ 仍为完全 Bernstein 函数。该极限可以是零函数。由有限逐点闭性和非负线性组合闭性，可进一步得到参数积分闭性。

例如 $\{K_s(t):s>0\}$ 为一族完全 Bernstein 函数，对每个 $t>0$，$s\mapsto K_s(t)$ 连续。设 $\nu$ 为 $(0,\infty)$ 上在紧子区间有限的正 Borel 测度，且积分 $\int_{(0,\infty)} K_s(t)d\nu(s)$ 对每个 $t$ 有限。将积分先限制于 $[1/n,n]$，采用网格直径趋零的有限非空 Borel 单元分割，以各单元代表点对应的函数值乘该单元的 $\nu$ 质量。由于连续函数在紧区间一致连续，有限非负和在每个固定 $t$ 处收敛到截断积分。故截断积分属于完全 Bernstein 类；再由非负性令 $n\to\infty$，通过单调收敛及点态闭性得到完整积分仍属于该类。完整积分须在每个正自变量处有限；不能省略此条件。

## 76.2　复合闭性

设 $F,G$ 为完全 Bernstein 函数，其中 $G$ 非零，故 $G(t)>0$ 对每个 $t>0$ 成立。对固定 $s>0$，由第75章倒数对偶，$1/G$ 是 Stieltjes 函数；$1+s/G$ 由非负线性组合仍为 Stieltjes 函数，且非零，故其倒数

$$
\frac{G(t)}{G(t)+s}=\frac{1}{1+s/G(t)}
$$

是完全 Bernstein 函数。将 $G(t)$ 代入 $F$ 的有理核表示，

$$
F(G(t))=a+bG(t)+\int_{(0,\infty)}\frac{G(t)}{G(t)+s}\,d\rho(s).
$$

对于固定 $t>0$，被积函数关于参数 $s$ 连续，并且其正积分有限，因为它等于 $F$ 在正点 $G(t)$ 处的积分项。$\rho$ 在紧子区间有限，由 76.1 得积分部分及整个 $F\circ G$ 都是完全 Bernstein 函数。若 $G$ 恒为零，须先将外层函数连续延拓至零点。由 73.4 取 $F(0)=F(0+)=a$，则复合是非负常数，仍在类中。

同理，若 $f$ 为 Stieltjes 函数、$G$ 非零且完全 Bernstein，则 $f\circ G$ 是 Stieltjes 函数。$f=0$ 时直接成立；否则 $1/f$ 完全 Bernstein，由复合结论得 $(1/f)\circ G$ 完全 Bernstein 且严格正，再取倒数即为 $f\circ G$。Stieltjes 函数本身不具有一般复合闭性：例如 $f(t)=1/t$，$f\circ f$ 等于 $t$，它不是 Stieltjes 函数。

## 76.3　分数幂与复合实例

第73章已证明 $t\mapsto t^\alpha$ 在 $0<\alpha<1$ 时属于完全 Bernstein 类。因此对任意非零完全 Bernstein 函数 $F$，$F^\alpha$ 仍属于该类，因为它是幂函数与 $F$ 的复合。此外 $\alpha=0$（值为一）及 $\alpha=1$（原函数）也成立。对非零 Stieltjes 函数 $f$，同样设 $0\le\alpha\le1$，先取倒数 $1/f$，再取 $\alpha$ 次幂，再取倒数，得到 $f^\alpha$ 属于 Stieltjes 类。对于零函数，当 $\alpha>0$ 时取幂仍为零；不需给 $0^0$ 作一般定义。

例如，由 $t^\alpha$、$1+t$ 和 $\log(1+t)$ 都属于完全 Bernstein，便可推出

$$
(1+t^\alpha)^\beta,\qquad
\log(1+t^\alpha),\qquad
\frac{t^\alpha}{1+t^\alpha}
$$

均属于完全 Bernstein 类，其中 $0<\alpha,\beta\le1$。第三式还可直接应用 76.2 的固定 $s=1$ 公式。另一方面 $t^p$ 在 $p>1$ 时二阶导数 $p(p-1)t^{p-2}>0$，而 Bernstein 函数必须凹，故分数幂闭性不能一般推广到所有正指数。

## 76.4　加权几何均值与对数均值

设 $F,G$ 为非零完全 Bernstein 函数。对 $0<\theta<1$，有下述归一化常数及几何均值的积分恒等式

$$
C_\theta=\int_0^\infty\frac{u^{\theta-1}}{1+u}\,du,\qquad
F^{1-\theta}G^\theta
=\frac1{C_\theta}\int_0^\infty s^{\theta-1}
\left(F^{-1}+sG^{-1}\right)^{-1}ds.
$$

第二个等式在每个正自变量处成立：括号内的倒数为 $F/(1+sF/G)$，再令 $u=sF/G$ 即得左边。归一化常数 $C_\theta$ 有限且严格正，因为被积函数在零附近及无穷处分别渐近于 $u^{\theta-1}$、$u^{\theta-2}$，无须额外使用反射公式的具体值。由倒数对偶及非负线性组合闭性，括号内逆和函数属于完全 Bernstein 类；其随 $s$ 连续，权测度 $s^{\theta-1}ds/C_\theta$ 在紧子区间上有限，且由该积分恒等式知每个正自变量处的积分有限。由 76.1 得几何均值仍属于完全 Bernstein 类。若其中一个函数为零，且 $0<\theta<1$，几何均值为零，结论仍成立。端点 $\theta=0,1$ 则分别取原函数，不需要用奇异的积分表示。

同理，两非零 Stieltjes 函数在 $0<\theta<1$ 时的加权几何均值也属于 Stieltjes 类，可通过倒数转化为两完全 Bernstein 函数的几何均值，再取倒数。若其中一函数为零且 $0<\theta<1$，几何均值为零；端点权重按相应原函数定义。加权几何均值闭性并不蕴含乘积闭性，例如 $F(t)=G(t)=t$ 时其乘积 $t^2$ 不在 Bernstein 类。

对非零 $F,G$，点态对数均值定义为

$$
L(F,G)(t)=
\begin{cases}
\dfrac{F(t)-G(t)}{\log F(t)-\log G(t)},&F(t)\ne G(t),\\
F(t),&F(t)=G(t).
\end{cases}
$$

通过计算指数函数的积分得到 $L(F,G)=\int_0^1 F^{1-\theta}G^\theta\,d\theta$。对每个固定的 $t$，被积函数在 $\theta$ 上连续，且具有有限的正上下界。对参数 $\theta$ 取有限等距 Riemann 和，每项是几何均值的非负线性组合。极限仍为完全 Bernstein 函数。对两非零 Stieltjes 函数可通过相同的积分平均证明该结论。上述讨论是正实标量函数的类封闭性；若把函数替换成不对易算子，均值如何定义及封闭的含义需另行讨论。

## 76.5 习题

<div data-mb-exercise="ch76-ex01">

**习题 76.1（逐点闭性与正积分）。** 利用 Stieltjes 类的点态闭性证明完全 Bernstein 类的点态闭性，再证明 76.1 所述连续参数正积分的封闭性。

</div>

<div data-mb-exercise="ch76-ex02">

**习题 76.2（复合闭性及反例）。** 证明两个非零完全 Bernstein 函数复合仍属于此类，并证明 Stieltjes 函数与非零完全 Bernstein 函数的复合属于 Stieltjes 类。给出反例说明不能任意交换复合函数类别。

</div>

<div data-mb-exercise="ch76-ex03">

**习题 76.3（分数幂的闭性及反例）。** 证明 $0<\alpha\le1$ 的幂运算同时保持完全 Bernstein 类和 Stieltjes 类，给出 $p>1$ 时对应幂封闭性的反例。

</div>

<div data-mb-exercise="ch76-ex04">

**习题 76.4（加权几何均值的积分式）。** 设 $F,G$ 非零且 $0<\theta<1$，通过一维正积分推导 $F^{1-\theta}G^\theta$ 的逆和表示，并证明它保持完全 Bernstein 类，再导出 Stieltjes 类的相应结论。

</div>

<div data-mb-exercise="ch76-ex05">

**习题 76.5（对数均值的积分式）。** 对同属完全 Bernstein 类或同属 Stieltjes 类的两个非零函数，证明对数均值的积分表示与相应类的封闭性。以 $F(t)=1+t,G(t)=1$ 为例算出具体函数，并写出它在 $t\downarrow0$ 时的极限。

</div>

[本章习题解答](SOLUTIONS.md#第七十六章)
