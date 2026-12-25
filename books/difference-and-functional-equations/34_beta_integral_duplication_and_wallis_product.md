# 第三十四章　两个连续阶乘的乘积、倍乘关系与 Wallis 无穷积

前两章研究了由 $F(x+1)=xF(x)$ 确定的 Gamma 函数及分数步长的比值。递推关系从一个参数移到下一个参数，而积分的变量代换还可以把两个独立参数合成一个参数。例如，一对 Gamma 函数的乘积可以化成 Beta 积分；其中相同参数的情形又精确连起 $x,x+1/2,2x$ 三处的函数值。这些恒等式将为下一章确定阶乘的渐近常数提供独立的依据。

## 34.1　Beta 积分把两个 Gamma 参数相加

对任意实数 $a,b>0$，定义
$$
 B(a,b)=\int_0^1 s^{a-1}(1-s)^{b-1}\,ds .
 \tag{34.1}
$$
在两端附近的可积性分别由 $a>0,b>0$ 保证。换元 $s\mapsto1-s$ 立即给 $B(a,b)=B(b,a)$。

**定理 34.1（Euler 的 Beta–Gamma 关系）。** 对 $a,b>0$，
$$
 B(a,b)=\frac{\Gamma(a)\Gamma(b)}{\Gamma(a+b)} .
 \tag{34.2}
$$
并且
$$
 B(a+1,b)=\frac{a}{a+b}B(a,b),\qquad
 B(a,b+1)=\frac{b}{a+b}B(a,b).
 \tag{34.3}
$$

**证明。** 由 Gamma 积分及非负函数的 Tonelli 定理，
$$
 \Gamma(a)\Gamma(b)
 =\int_0^\infty\int_0^\infty
     u^{a-1}v^{b-1}e^{-(u+v)}\,du\,dv .
$$
取 $r=u+v$、$s=u/(u+v)$，这是正象限与 $(0,\infty)\times(0,1)$ 之间的光滑双射，逆变换为 $u=rs,v=r(1-s)$，Jacobi 行列式的绝对值为 $r$。在变换公式下，原积分成为
$$
 \int_0^\infty r^{a+b-1}e^{-r}dr
    \int_0^1s^{a-1}(1-s)^{b-1}ds
 =\Gamma(a+b)B(a,b).
$$
$\Gamma(a+b)>0$，除去即得 (34.2)。利用上一章递推 $\Gamma(a+1)=a\Gamma(a)$ 及分母的相同递推给 (34.3)。证毕。

例如当 $b=n+1$ 为正整数，(34.2) 给
$$
 B(a,n+1)=\frac{n!}{a(a+1)\cdots(a+n)},
$$
恰好是第三十二章直接由分部积分得出的有限乘积公式。

## 34.2　比例变量的全部整数阶矩

将 $s^{a-1}(1-s)^{b-1}/B(a,b)$ 作为 $(0,1)$ 上的概率密度，只涉及同一个正积分的归一化。这提供一个具体方法来解释 $B$ 参数的整数移动。

**命题 34.2（Beta 密度的矩）。** 若随机变量 $S$ 具有上述密度，定义升阶乘 $(a)_k=a(a+1)\cdots(a+k-1)$（$(a)_0=1$）。则对非负整数 $k,\ell$，
$$
 \mathbb E[S^k(1-S)^\ell]
 =\frac{(a)_k(b)_\ell}{(a+b)_{k+\ell}} .
 \tag{34.4}
$$
特别地，
$$
 \mathbb E S=\frac{a}{a+b},\qquad
 \operatorname{Var}S=\frac{ab}{(a+b)^2(a+b+1)} .
 \tag{34.5}
$$

**证明。** 将相应幂乘入概率密度，积分即为 $B(a+k,b+\ell)/B(a,b)$，由 (34.2) 与 Gamma 递推给 (34.4)。取 $(k,\ell)=(1,0),(2,0)$ 先求一阶矩与二阶原点矩，再将二阶矩减一阶矩的平方，通分得到 (34.5)。证毕。

在上述 $r,s$ 变换中，若 $u,v$ 独立且分别具有密度 $u^{a-1}e^{-u}/\Gamma(a)$、$v^{b-1}e^{-v}/\Gamma(b)$，联合密度变为两个单变量密度的积：
$$
 \frac{r^{a+b-1}e^{-r}}{\Gamma(a+b)}
       \frac{s^{a-1}(1-s)^{b-1}}{B(a,b)} .
$$
因此和 $r$ 与比例 $s$ 独立。这不是由二者的不相关性推断出的，而是完整联合密度因式分解的结果。

## 34.3　Legendre 倍乘恒等式

对称的 Beta 积分 $B(x,x)$ 有特别简单的换元。令 $y=2s-1$，则 $s(1-s)=(1-y^2)/4$。所以
$$
 \begin{aligned}
 B(x,x)&=2^{1-2x}\int_{-1}^1(1-y^2)^{x-1}dy\\
       &=2^{1-2x} B(1/2,x).
 \end{aligned}
 \tag{34.6}
$$
第二步先用偶性将积分限制在 $y>0$，再令 $t=y^2$；因 $x>0$，每一个积分均收敛。

**定理 34.3（Legendre 倍乘公式）。** 对所有 $x>0$，
$$
 \Gamma(x)\Gamma(x+1/2)
   =2^{1-2x}\sqrt\pi\,\Gamma(2x).
 \tag{34.7}
$$

**证明。** 在 (34.6) 左边用 (34.2) 写成 $\Gamma(x)^2/\Gamma(2x)$，右边写成 $2^{1-2x}\Gamma(1/2)\Gamma(x)/\Gamma(x+1/2)$。因为 $\Gamma(x)>0$，约去该因子并整理。第三十二章已经用 Gaussian 积分得到 $\Gamma(1/2)=\sqrt\pi$，故得 (34.7)。证毕。

这里的倍乘并非朴素的 $\Gamma(2x)=\Gamma(x)^2$。额外的半步因子以及 $2^{2x-1}/\sqrt\pi$ 必须一起出现。例如 $x=1/2$ 时两边同为 $\sqrt\pi$；$x=1$ 时两边同为 $\sqrt\pi/2$。

## 34.4　三角积分的递推与 Wallis 极限

定义 $I_j=\int_0^{\pi/2}\sin^j\theta\,d\theta$ 对整数 $j\ge0$。显然 $I_0=\pi/2,I_1=1$。由区间内 $\sin\theta\in[0,1]$，得到 $I_j>I_{j+1}>0$。为了计算高次的积分，以下递推是精确的。

**引理 34.4（三角幂积分递推）。** 对整数 $j\ge2$，
$$
 I_j=\frac{j-1}{j}I_{j-2}.
 \tag{34.8}
$$

**证明。** 把 $\sin^j\theta$ 写成 $\sin^{j-1}\theta\sin\theta$ 并分部积分，将第二项积分为 $-\cos\theta$。边界项为零，剩下
$$
 I_j=(j-1)\int_0^{\pi/2}\sin^{j-2}\theta\cos^2\theta\,d\theta
    =(j-1)(I_{j-2}-I_j).
$$
移项得 (34.8)。证毕。

定义中心二项式比例
$$
 c_n=4^{-n}\binom{2n}{n}
     =\prod_{j=1}^n\frac{2j-1}{2j}\quad(n\ge0),
 \tag{34.9}
$$
空积取一。逐次迭代 (34.8)，得
$$
 I_{2n}=\frac\pi2 c_n,\qquad
 I_{2n+1}=\prod_{j=1}^n\frac{2j}{2j+1}
         =\frac1{(2n+1)c_n}.
 \tag{34.10}
$$
第二个公式中的末端 $2n+1$ 来自奇数因子链的首尾相消。

**定理 34.5（Wallis 无穷积与中心二项式渐近）。** 有
$$
 \lim_{n\to\infty}\prod_{j=1}^n\frac{(2j)^2}{(2j-1)(2j+1)}
               =\frac\pi2,\qquad
 \lim_{n\to\infty}\sqrt n\,c_n=\frac1{\sqrt\pi}.
 \tag{34.11}
$$

**证明。** 单调性给 $I_{2n+2}< I_{2n+1}<I_{2n}$，由递推 $I_{2n+2}/I_{2n}=(2n+1)/(2n+2)$，故
$$
 \frac{2n+1}{2n+2}<\frac{I_{2n+1}}{I_{2n}}<1 .
$$
夹逼得到该比值趋一。按 (34.10)，比值恰为 $2/[\pi(2n+1)c_n^2]$，所以 $(2n+1)c_n^2\to2/\pi$。将它乘 $n/(2n+1)$ 取极限并用 $c_n>0$ 开正平方根，得第二个式子。另一方面所求有限积恰为 $1/[(2n+1)c_n^2]$，所以极限为 $\pi/2$。证毕。

由同一不等式可直接得到有限尺度的界：对 $n\ge1$，
$$
 \frac1{\pi(n+1/2)}<c_n^2<
     \frac{2(2n+2)}{\pi(2n+1)^2}.
 \tag{34.12}
$$
这些界的比值趋一，且完全不依赖已经知道阶乘的 Stirling 渐近。

## 34.5　一般倍乘的形式先由唯一性得到

令整数 $m\ge1$，定义
$$
 F_m(x)=m^x\prod_{j=0}^{m-1}\Gamma((x+j)/m),\qquad x>0 .
$$
平移 $x\mapsto x+1$，大多数 Gamma 因子相消；剩下因子的参数由 $x/m$ 增至 $x/m+1$。因此
$$
 F_m(x+1)=m\frac{\Gamma(x/m+1)}{\Gamma(x/m)}F_m(x)
         =xF_m(x).
$$
每个 $\log\Gamma((x+j)/m)$ 凸，$x\log m$ 为线性函数，所以 $\log F_m$ 凸，且 $F_m(1)>0$。第三十二章 Bohr–Mollerup 唯一性给
$$
 F_m(x)=F_m(1)\Gamma(x).
 \tag{34.13}
$$
这说明一般倍乘的全部参数依赖已经由递推、凸性决定，只剩一个仅依赖整数 $m$ 的常数。下一章利用严格的 Stirling 余项和 Wallis 极限计算这个常数，而无需另外引入新的积分自由度。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　整数参数。** 用 (34.2) 计算 $B(3,4)$，并通过展开 $(1-s)^3$ 后直接积分独立核对。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　Beta 矩与参数规模。** 取 $a=2,b=3$，求 $\mathbb E S,\mathbb E S^2,\operatorname{Var}S$ 及 $\mathbb E[S(1-S)^2]$。若参数改为 $2r,3r$（$r>0$），均值、方差分别怎样变化？

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　倍乘与半整数。** 在 (34.7) 中取 $x=n+1/2$（整数 $n\ge0$），由 Gamma 的整数取值推出 $\Gamma(n+1/2)$ 的精确阶乘公式。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　Wallis 部分积。** 计算 $I_2,I_3,I_4,I_5$，求 $n=2$ 的有限 Wallis 积。证明所有有限积严格小于 $\pi/2$ 且逐项递增。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　一般倍乘未定常数。** 在 (34.13) 中取 $m=2$，求 $F_2(1)$ 并核对 (34.7)。为什么不能仅凭此唯一性证明就立即写出任意 $m$ 的常数的显式值？

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
