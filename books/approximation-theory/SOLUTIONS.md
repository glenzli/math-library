# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1**

固定 $x\in[0,1]$，简记 $p_k=p_{n,k}(x)$。当 $n\ge3$ 且 $3\le k\le n$ 时，由定义 1.4 的阶乘公式，
$$
k(k-1)(k-2)\binom nk=n(n-1)(n-2)\binom{n-3}{k-3}.
$$
低于 $3$ 的三个下标对应的项均为零。令 $j=k-3$，用二项式定理得
$$
\begin{aligned}
\sum_{k=0}^n k(k-1)(k-2)p_k
&=n(n-1)(n-2)x^3
  \sum_{j=0}^{n-3}\binom{n-3}{j}x^j(1-x)^{n-3-j}\\
&=n(n-1)(n-2)x^3.
\end{aligned}
$$
当 $n=1,2$ 时，左边每一项都为零，右边也为零，所以这个结果对所有正整数 $n$ 都成立。

由于 $k^3=k(k-1)(k-2)+3k(k-1)+k$，再代入命题 1.6 证明中得到的 $\sum k(k-1)p_k=n(n-1)x^2$ 和 $\sum kp_k=nx$，可得
$$
(B_nw)(x)=\frac{(n-1)(n-2)x^3+3(n-1)x^2+x}{n^2}.
$$
在 $x=\tfrac12$ 处，右边化为 $\tfrac18+\tfrac{3}{8n}$。由于 $w(\tfrac12)=\tfrac18$，定义 1.1 给出 $\|B_nw-w\|_\infty\ge \tfrac{3}{8n}$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2**

由定义 1.4 将两个有限和相减，再用命题 1.5 的非负性和权重和为 $1$，对每个 $x\in[0,1]$ 有
$$
\begin{aligned}
|(B_nf)(x)-(B_ng)(x)|
&\le\sum_{k=0}^n |f(k/n)-g(k/n)|\,p_{n,k}(x)\\
&\le D\sum_{k=0}^n p_{n,k}(x)=D.
\end{aligned}
$$
取最大值得第一个不等式。每个 $k/n$ 都属于 $[0,1]$，所以样点上的最大误差 $D$ 不超过全区间的最大误差 $\|f-g\|_\infty$。

系数 $1$ 不能统一减小。取 $f\equiv1$、$g\equiv0$，则 $D=1$，而由命题 1.5 得 $B_nf\equiv1$、$B_ng\equiv0$，第一个不等式取等号。若所有样点上都有 $f(k/n)\le g(k/n)$，则 $(B_ng)(x)-(B_nf)(x)$ 是样点差 $g(k/n)-f(k/n)$ 的非负加权和，因而在全区间上非负。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3**

固定 $x\in[0,1]$，记 $p_k=p_{n,k}(x)$、$d_k=|k/n-x|$。定义 1.4、命题 1.5 以及题设的差值上界给出
$$
|(B_nf)(x)-f(x)|
\le\sum_{k=0}^n |f(k/n)-f(x)|p_k
\le L\sum_{k=0}^n d_kp_k.
$$
把有限和的 Cauchy–Schwarz 不等式用于 $d_k\sqrt{p_k}$ 与 $\sqrt{p_k}$，再用命题 1.5 和命题 1.6，得到
$$
\sum_{k=0}^n d_kp_k
\le\left(\sum_{k=0}^n d_k^2p_k\right)^{1/2}
   \left(\sum_{k=0}^n p_k\right)^{1/2}
=\sqrt{\frac{x(1-x)}{n}}\le\frac{1}{2\sqrt n}.
$$
逐点上界与 $x$ 无关，取最大值便得所求估计。整个计算不需要除以 $L$，故也包括 $L=0$ 的情形。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4**

在定义 1.4 的有限和里，只有 $k=n$ 的读数不为零，故 $(B_nh)(x)=p_{n,n}(x)=x^n$。对每个固定的 $0\le x<1$，有 $x^n\to0=h(x)$；在 $x=1$ 处，$x^n=1=h(1)$。因此按定义 1.2，$B_nh$ 逐点收敛到 $h$。

但固定 $n$ 后，误差在 $x<1$ 时为 $x^n$，可以随着 $x$ 从左侧靠近 $1$ 而任意接近 $1$；在 $x=1$ 处误差为零。所以误差的上确界对每个 $n$ 都等于 $1$，且不取到。特别地，不可能按定义 1.2 用同一个 $N$ 让所有位置的误差小于 $\tfrac12$，故收敛不一致。

对任意实多项式 $P$，记 $E=\sup_{x\in[0,1]}|P(x)-h(x)|$。当 $x<1$ 时，$|P(x)|\le E$；由 $P$ 在 $1$ 处连续，从左侧取极限得 $|P(1)|\le E$。而在 $1$ 处的误差是 $|1-P(1)|\le E$，所以
$$
1\le |P(1)|+|1-P(1)|\le 2E.
$$
因此 $E\ge\tfrac12$。常数多项式 $P\equiv\tfrac12$ 在全区间上的绝对误差恰为 $\tfrac12$，所以最小值就是 $\tfrac12$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5**

若 $a=b$，取常数多项式 $P_n\equiv f(a)$，每个 $n$ 的误差都是零。

若 $a<b$，令 $F(t)=f(a+(b-a)t)$，$t\in[0,1]$。由仿射映射与 $f$ 的连续性，$F\in C([0,1])$，满足定理 1.9 的假设。把 $B_nF$ 的自变量换成 $(x-a)/(b-a)$，得到多项式
$$
P_n(x)=\sum_{k=0}^n
 f\!\left(a+(b-a)\frac{k}{n}\right)\binom nk
 \left(\frac{x-a}{b-a}\right)^k
 \left(\frac{b-x}{b-a}\right)^{n-k}.
$$
各项都是次数至多为 $n$ 的多项式，所用样点为 $a+(b-a)k/n$（$k=0,\ldots,n$）。当 $x$ 遍历 $[a,b]$ 时，$t=(x-a)/(b-a)$ 恰好遍历 $[0,1]$，并且 $f(x)=F(t)$、$P_n(x)=(B_nF)(t)$。因此
$$
\max_{x\in[a,b]}|P_n(x)-f(x)|=\|B_nF-F\|_\infty\longrightarrow0,
$$
其中极限来自定理 1.9。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 令 $t=|x-1|$。当 $x$ 遍历 $[0,2]$ 时，$t$ 遍历 $[0,1]$，且
$$
f(x)=1+t-t^2=\frac54-\left(t-\frac12\right)^2.
$$
故最大值 $5/4$ 恰在 $t=1/2$ 时取到，对应 $x=1/2,3/2$；最小值 $1$ 恰在 $t=0$ 或 $t=1$ 时取到，对应 $x=0,1,2$。函数连续，由命题 2.2 得
$$
c_*=\frac{1+5/4}{2}=\frac98,\qquad E_0(f)=\frac18.
$$
减去常数不改变取得极值的位置。所以 $f-c_*$ 在 $x=1/2,3/2$ 处取最大值 $1/8$，在 $x=0,1,2$ 处取最小值 $-1/8$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 代入三个节点，有
$$
p(0)=c_0,\qquad p(1)=c_0+c_1+c_2,\qquad p(-1)=c_0-c_1+c_2.
$$
后两式相减得 $c_1$，相加后再用第一式消去 $c_0$，得
$$
c_0=p(0),\qquad
c_1=\frac{p(1)-p(-1)}2,\qquad
c_2=\frac{p(1)+p(-1)}2-p(0).
$$
三个节点的绝对值都不超过 $\|p\|_\infty$。由三角不等式，
$$
|c_0|\le\|p\|_\infty,\qquad
|c_1|\le\|p\|_\infty,\qquad
|c_2|\le2\|p\|_\infty.
$$
分别取 $p(x)=1$、$p(x)=x$ 和 $p(x)=2x^2-1$，三者在 $[-1,1]$ 上的范数都为 $1$，对应的 $|c_0|,|c_1|,|c_2|$ 分别为 $1,1,2$。所以三个常数都不能减小，即 $(A_0,A_1,A_2)=(1,1,2)$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 对任意 $p\in\mathcal P_1$，令 $r(x)=x^2-p(x)$，$d=\|r\|_\infty$。由 $p(0)+p(1)-2p(1/2)=0$ 得
$$
r(0)+r(1)-2r(1/2)=1-2\cdot\frac14=\frac12.
$$
由于 $r(0),r(1),-r(1/2)$ 都不超过 $d$，所以 $1/2\le 4d$，即 $d\ge1/8$。

若 $d=1/8$，上述三项的上界必须同时取到，否则加权和会小于 $4d$。特别地，$r(0)=r(1)=1/8$，故 $p(0)=-1/8$，$p(1)=7/8$。次数不超过一的多项式由两个端点值唯一确定，所以能取到下界的候选只能是 $p_*(x)=x-1/8$。核对整个区间：
$$
x^2-p_*(x)=\left(x-\frac12\right)^2-\frac18.
$$
平方项在 $[0,1]$ 上的最小值是零，最大值是 $1/4$，所以绝对误差的最大值恰为 $1/8$。因此 $E_1(f)=1/8$，且 $p_*$ 是唯一的最佳多项式逼近。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 由于 $g$ 在非退化闭区间上连续，且 $n$ 是固定的非负整数，定理 2.5 给出 $g$ 的一个最佳多项式 $p_g\in\mathcal P_n$。由定义 2.1 和三角不等式，
$$
E_n(f)\le\|f-p_g\|_\infty
\le\|f-g\|_\infty+\|g-p_g\|_\infty
=\|f-g\|_\infty+E_n(g).
$$
交换 $f,g$ 得 $E_n(g)-E_n(f)\le\|f-g\|_\infty$，两式合起来就是所求不等式。

再固定 $q\in\mathcal P_n$。当 $p$ 遍历 $\mathcal P_n$ 时，$p-q$ 也恰好遍历 $\mathcal P_n$：减去 $q$ 仍在空间内，而每个 $s\in\mathcal P_n$ 都可写成 $(s+q)-q$。因此
$$
E_n(f+q)
=\inf_{p\in\mathcal P_n}\|f-(p-q)\|_\infty
=\inf_{s\in\mathcal P_n}\|f-s\|_\infty
=E_n(f).
$$

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 记 $\lambda=L(f)$。对每个 $u\in Y$，有 $L(f-u)=\lambda$。由例题 2.7 中的估计 $|L(g)|\le 2\|g\|_\infty$，得 $\|f-u\|_\infty\ge|\lambda|/2$。用该例中的 $h_k$ 构造
$$
u_k=f-\frac{\lambda}{2-1/k}\,h_k.
$$
因为 $L(h_k)=2-1/k$，所以 $L(u_k)=0$，即 $u_k\in Y$。又因为 $\|h_k\|_\infty=1$，
$$
\|f-u_k\|_\infty=\frac{|\lambda|}{2-1/k}\longrightarrow\frac{|\lambda|}{2}.
$$
结合上下界，$d(f,Y)=|L(f)|/2$。

若 $\lambda=0$，则 $f\in Y$，且 $f$ 本身是唯一的最近点，因为只有 $u=f$ 才有 $\|f-u\|_\infty=0$。若 $\lambda\ne0$，对任意 $u\in Y$，函数 $g=(f-u)/\lambda$ 满足 $L(g)=1$。例题 2.7 已证明，任何满足这个条件的连续函数都有 $\|g\|_\infty>1/2$。因此 $\|f-u\|_\infty>|\lambda|/2$，不存在最近点。

最后，$P$ 的线性来自 $L$ 的线性。因为 $L(2x)=1$，有 $L(Pf)=L(f)-L(f)=0$，所以 $Pf\in Y$。而对每个 $u\in Y$，$Pu=u$。故 $P$ 的值域恰为 $Y$，且 $P(Pf)=Pf$。它还有统一的范数界
$$
\|Pf\|_\infty\le\|f\|_\infty+2|L(f)|\le5\|f\|_\infty.
$$
所以 $P$ 是到 $Y$ 的有界线性投影。但对 $f(x)=2x$，它给出 $Pf=0$，误差为 $2$，大于距离 $1/2$。线性投影与取最近点不是一回事。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 由定义 3.3 的递推，$T_2(x)=2x^2-1$，$T_3(x)=4x^3-3x$，所以
$$
T_4(x)=2x(4x^3-3x)-(2x^2-1)=8x^4-8x^2+1.
$$

对 $x\in[-1,1]$，取唯一的 $\theta\in[0,\pi]$ 使 $x=\cos\theta$。由命题 3.4，$T_n(x)=0$ 当且仅当 $\cos(n\theta)=0$。由于 $0\le n\theta\le n\pi$，这等价于
$$
n\theta=\frac{(2j-1)\pi}{2},\qquad j=1,\ldots,n.
$$
因而全部零点为
$$
\cos\frac{(2j-1)\pi}{2n},\qquad j=1,\ldots,n.
$$
余弦在 $[0,\pi]$ 上严格递减，所以这 $n$ 个零点互异。命题 3.4 给出 $\deg T_n=n$。若其中有一个零点的重数大于 $1$，这些零点的重数之和就会超过 $n$，与因式定理矛盾。因此它们都是单根。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 对每个 $q\in\mathcal P_3$，令 $p=(f-q)/(-2)$。因为 $f-q$ 的最高项为 $-2x^4$，所以 $p\in\mathcal M_4$。反过来，任给 $p\in\mathcal M_4$，令 $q=f+2p$，四次项相消，故 $q\in\mathcal P_3$。这是一一对应，并且
$$
\|f-q\|_\infty=2\|p\|_\infty.
$$
由定理 3.6 和命题 3.9，右边只在 $p=C_4$ 时达到最小值。由练习 3.1，
$$
C_4(x)=\frac18T_4(x)=x^4-x^2+\frac18.
$$
因此唯一的最佳逼近多项式为
$$
q_*(x)=f(x)+2C_4(x)=x^3-2x^2-x+\frac54.
$$
误差为 $f-q_*=-2C_4$，其范数为 $2\cdot 2^{1-4}=\frac14$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 记 $r(x)=x^4-ax-b$，$M=\|r\|_\infty$。则
$$
r(0)=-b,\qquad \frac{r(-1)+r(1)}2=1-b.
$$
所以 $|b|\le M$，且 $|1-b|\le M$。由 $1\le |b|+|1-b|\le 2M$，得到 $M\ge\frac12$。取 $q(x)=\frac12$，由于 $0\le x^4\le1$，误差的绝对值不超过 $\frac12$，并在 $x=0$ 处达到它。故最小值为 $\frac12$。

若达到最小值，则 $|b|\le\frac12$ 和 $|1-b|\le\frac12$ 一起迫使 $b=\frac12$。此时两个端点的误差分别为 $\frac12+a$ 和 $\frac12-a$。两者都不能大于 $\frac12$，故 $a\le0$ 且 $a\ge0$，即 $a=0$。因此只有 $q(x)=\frac12$ 达到最小值。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 当 $a<b$ 时，令 $c=(a+b)/2$，$h=(b-a)/2>0$。代换 $x=c+hu$ 把 $[-1,1]$ 一一映到 $[a,b]$。对 $p\in\mathcal M_n$，设
$$
P(u)=h^{-n}p(c+hu).
$$
$p(c+hu)$ 的最高项是 $h^nu^n$，所以 $P$ 首一且次数为 $n$。反过来，每个首一 $n$ 次多项式 $P$ 都对应 $p(x)=h^nP((x-c)/h)$，后者仍是首一 $n$ 次多项式。并且
$$
\max_{x\in[a,b]}|p(x)|=h^n\max_{u\in[-1,1]}|P(u)|.
$$
由定理 3.6 和命题 3.9，最小值为 $h^n2^{1-n}$，且只在 $P=C_n$ 时取到。因此唯一的最优多项式为
$$
p_*(x)=h^n2^{1-n}T_n\!\left(\frac{x-c}{h}\right).
$$

当 $a=b$ 时，目标量变成 $|p(a)|$。多项式 $(x-a)^n$ 使它等于 $0$，所以最小值是 $0$。由因式定理，最优多项式恰为 $p(x)=(x-a)r(x)$，其中 $r$ 是任意首一 $n-1$ 次多项式。$n=1$ 时只有 $r=1$；$n\ge2$ 时，例如 $r=(x-a)^{n-1}$ 和 $r=(x-a)^{n-1}+1$ 都可选，因而最优多项式不唯一。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 先设 $0<t<1$。试取奇多项式 $R_t(x)=x^3-cx$，这样负半边的值自动与正半边的值相反。为使 $1$ 和 $t$ 处的值也互为相反数，令 $1-c=-(t^3-ct)$，解得
$$
c=\frac{1+t^3}{1+t}=1-t+t^2.
$$
令 $A=t(1-t)>0$。在依次排列的四个点 $1,t,-t,-1$ 上，$R_t$ 的值依次为 $A,-A,A,-A$，故它在 $S_t$ 上的最大绝对值是 $A$。

若另一个首一三次多项式 $p$ 在 $S_t$ 上的最大绝对值小于 $A$，则 $R_t-p$ 在这四个点依次为正、负、正、负。沿用定理 3.6 的严格交替论证，由介值定理，相邻两点间的三个开区间各有一个零点。然而 $R_t-p$ 非零且次数不超过 $2$，不可能有三个互异实零点。因此最小值就是 $A$。

当 $t=0$ 或 $t=1$ 时，采样点发生重合。这时 $R_t(x)=x^3-x$ 在 $S_t$ 的每个点上都为零，所以最小值仍等于 $t(1-t)$。在全部 $0\le t\le1$ 上，
$$
t(1-t)=\frac14-\left(t-\frac12\right)^2.
$$
由定理 3.6，首一三次多项式在整个 $[-1,1]$ 上的最小一致范数是 $\frac14$。两者恰在 $t=\frac12$ 时相等，此时四个采样点正是 $T_3$ 的交替极值点。

</div>
