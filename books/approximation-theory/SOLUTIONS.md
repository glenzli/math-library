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

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**解 4.1。** 任一候选函数 $q(x)=P(x^2)$ 都满足 $q(x)=q(-x)$，故
$$
|f(x)-f(-x)|\le |f(x)-q(x)|+|f(-x)-q(-x)|\le2\|f-q\|_\infty.
$$
取最大值得下界。设 $f_{\mathrm e}(x)=(f(x)+f(-x))/2$。它是连续偶函数，可写成 $h(x^2)$，其中 $h(t)=f_{\mathrm e}(\sqrt t)$ 在 $[0,1]$ 上连续。第一章的一致逼近定理说明 $P(x^2)$ 可以任意精确地逼近 $f_{\mathrm e}$。由三角不等式，此时对 $f$ 的误差至多为 $\|f-f_{\mathrm e}\|_\infty$ 加上任意小的正数；而 $\|f-f_{\mathrm e}\|_\infty=\frac12\max_x|f(x)-f(-x)|$。所以该下界正是下确界。

对 $f(x)=x^3+x^2$，下确界为 $1$。取 $P(t)=t$ 即可达到，因为 $\|f-x^2\|_\infty=\|x^3\|_\infty=1$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**解 4.2。** 若没有公共零点，开集 $\{t:a(t)\ne0\}$（$a\in A$）覆盖 $K$。取有限子覆盖，对应函数记为 $a_1,\ldots,a_N$。令 $r=\sum_{j=1}^N a_j^2\in A$。它在每点都严格为正，由紧性取 $m=\min_K r>0$，$M=\max_K r\ge m$。多项式 $q_n(t)=1-(1-t/M)^n$ 的常数项为零，所以 $q_n(r)\in A$，即使没有单位也可以使用其中的每一项。并且
$$
\|1-q_n(r)\|_\infty\le(1-m/M)^n\longrightarrow0.
$$
因此 $B=\operatorname{cl}_\infty A$ 含单位。它是实子代数，沿用 $A$ 的分离性质。定理 4.4 说明 $B$ 稠密；再由 $B$ 闭，得 $B=C(K,\mathbb R)$。

若有公共零点，分离点保证这样的点至多一个，记为 $x_0$。连续求值可沿一致极限保留零值，故 $B$ 中的函数都在 $x_0$ 为零。反过来，$A^+=A+\mathbb R1$ 是含单位且分离点的实子代数：展开两个元素的乘积，除常数项之外全部属于 $A$。对 $f(x_0)=0$ 的连续实函数和 $\varepsilon>0$，由定理 4.4 可取 $a\in A$、$c\in\mathbb R$ 使 $\|f-(a+c)\|_\infty<\varepsilon/2$。在 $x_0$ 处有 $a(x_0)=0$，故 $|c|<\varepsilon/2$，从而 $\|f-a\|_\infty<\varepsilon$。所以这类 $f$ 全在 $B$ 中。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**解 4.3。** 记 $A_X,A_Y$ 为两个给定代数。有限和构成线性空间，两个和相乘时，逐项展开成有限个乘积，每项在 $X$ 一侧是两个 $A_X$ 函数之积，在 $Y$ 一侧是两个 $A_Y$ 函数之积，因此仍属于该族。它含 $1_X(x)1_Y(y)$。两个积空间点的 $X$ 坐标若不同，用 $A_X$ 中的分离函数乘以 $1_Y$ 就可分离它们；若 $X$ 坐标相同，改用 $A_Y$ 中的分离函数乘以 $1_X$。由有限积的紧性，$X\times Y$ 紧 Hausdorff，定理 4.4 适用。

但一个乘积有额外约束。设 $G(u,v)=a(u)b(v)$，$D=\|1+uv-G\|_\infty$，以 $G_{ij}=G(i,j)$ 表示四个角的值。它们满足 $G_{00}G_{11}=G_{01}G_{10}$。若 $D<1/5$，四个值都为正，于是
$$
G_{00}G_{11}-G_{01}G_{10}
\ge (1-D)(2-D)-(1+D)^2=1-5D>0,
$$
矛盾。这就给出了 $D\ge1/5$。取
$$
a(u)=\frac45+\frac25u,\qquad b(v)=1+\frac v2,
$$
则 $1+uv-a(u)b(v)=(1-2u)(1-2v)/5$，误差范数恰为 $1/5$。一个乘积确实无法达到任意精度，尽管两个乘积已能精确写出这里的目标。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**解 4.4。** 令 $z=e^{it}$。$P(e^{it})e^{imt}$ 的每项频率至少为 $m>0$，所以它在一整周期上的平均为零。于是 $(e^{-imt}-P(e^{it}))e^{imt}$ 的平均是 $1$，由 $|e^{imt}|=1$ 得 $\|z^{-m}-P(z)\|_\infty\ge1$。零多项式达到 $1$。

添入 $z^{-m}$ 后，利用原来已有的 $z^{m-1}$，可构造 $z^{m-1}z^{-m}=z^{-1}$。因此所有整数次幂都在新代数中。反过来，由 $z,z^{-m}$ 的多项式运算得到的都是有限 Laurent 多项式；故新代数恰是例 4.8 中的一致稠密代数。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**解 4.5。** 保留常数多项式就有单位。$\tanh:\mathbb R\to(-1,1)$ 是严格递增且连续可逆的双射，所以 $\tanh x$ 分离点。每个 $P(\tanh x)$ 在 $x\to+\infty$ 和 $x\to-\infty$ 时分别趋向 $P(1),P(-1)$。

若 $f$ 能由这些函数任意一致逼近，给定 $\eta>0$ 取 $P$ 使 $\|f-P(\tanh(\cdot))\|_\infty<\eta/3$。$P(\tanh x)$ 在正无穷端有极限，故对充分大的 $x,y$，它的两点值相差小于 $\eta/3$。三角不等式于是给出 $|f(x)-f(y)|<\eta$。先令 $x,y$ 取正整数，知 $\{f(n)\}$ 是 Cauchy 列，故趋于某个实数；再在尾部不等式中令 $y=n\to\infty$，知所有实数 $x$ 趋正无穷时也趋于同一极限。负无穷端用 $f(-n)$ 同理。

反之，若两端都有有限极限，函数 $g(t)=f(\operatorname{arctanh}t)$ 在 $(-1,1)$ 上连续，可用两端的极限值连续地补到 $[-1,1]$ 上。第一章的 Bernstein 一致逼近经仿射换元给出多项式 $P$ 任意一致逼近 $g$。将 $t=\tanh x$ 代回，就得到对 $f$ 的一致逼近。故闭包恰是两端各有有限极限的连续实函数。

最后，对任意 $q\in A$，令 $L=\lim_{x\to+\infty}q(x)$。在 $x=\pi/2+2\pi n$ 和 $x=3\pi/2+2\pi n$ 上分别取极限，得 $\|\sin-q\|_\infty\ge\max\{|1-L|,|-1-L|\}\ge1$。取 $q=0$ 达到 $1$，所以所求距离为 $1$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**解 5.1。** $S_2(t)=1+e^{it}$，所以 $|S_2(t)|^2=2+2\cos t$，再平方得 $|S_2(t)|^4=6+8\cos t+2\cos(2t)$。其平均值为 $6$，故
$$
J_2(t)=1+\frac43\cos t+\frac13\cos(2t).
$$
此时 $g(\theta)=\cos^2\theta=\frac12+\frac12\cos(2\theta)$。先代入 $\cos(2(\theta-t))$ 的和差角公式。正弦项因积分奇偶性而消失；而 $\int\cos(2t)J_2(t)\,d\mu(t)=1/6$，因为三个频率 $0,1,2$ 互相正交且 $\int\cos^2(2t)\,d\mu(t)=1/2$。因而
$$
Q_2(\theta)=\frac12+\frac1{12}\cos(2\theta),\qquad
P_2[f](x)=\frac5{12}+\frac{x^2}{6}.
$$
误差 $P_2[f](x)-x^2=\frac5{12}(1-2x^2)$，绝对值最大为 $5/12$。但 $f$ 本身就是二次多项式，$E_2(f)=0$。所以即使次数足够精确表示目标，这个平均构造也不一定精确。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**解 5.2。** 由引理 5.3 中的 $|S_m(t)|\le\pi/|t|$ 与 $Z_m\ge 2m^3/3$，
$$
\begin{aligned}
\int_{\rho\le |t|\le\pi}J_m(t)\,d\mu(t)
&\le \frac{\pi^3}{Z_m}\int_\rho^\pi t^{-4}\,dt\\
&=\frac{\pi^3}{3Z_m}(\rho^{-3}-\pi^{-3})
\le \frac{\pi^3}{2m^3\rho^3}.
\end{aligned}
$$
另一方面，积分不超过总质量 $1$。这证明了所需的最小值上界。

从 $Q_m(\theta_0)$ 减去 $g(\theta_0)$ 时，利用 $\int J_m\,d\mu=1$ 把差放进积分。原点附近 $|t|<\rho$ 的部分恒为零，剩下部分的函数差绝对值不超过 $2\|g\|_\infty$，于是
$$
|Q_m(\theta_0)-g(\theta_0)|
\le 2\|g\|_\infty\min\!\left\{1,\frac{\pi^3}{2m^3\rho^3}\right\}.
$$
对固定 $\rho>0$，这是该点上的 $m^{-3}$ 阶上界，并不是对整个函数的一致 $m^{-3}$ 阶上界。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**解 5.3。** 令 $h=2/(n+1)$，$a=h^\alpha/2$。在节点 $x_j=-1+jh$（$0\le j\le n+1$）上取 $f_n(x_j)=(-1)^j a$，每相邻节点间作线性插值。每段斜率的绝对值为 $2a/h=h^{\alpha-1}$；跨段逐段相加，所以整个函数的 Lipschitz 常数不超过 $h^{\alpha-1}$。设 $r=|x-y|$。若 $0<r\le h$，有
$$
|f_n(x)-f_n(y)|\le h^{\alpha-1}r
=r^\alpha(r/h)^{1-\alpha}\le r^\alpha.
$$
若 $r\ge h$，函数的值域落在 $[-a,a]$，故差不超过 $2a=h^\alpha\le r^\alpha$。$r=0$ 时不等式显然成立。

若某个次数不超过 $n$ 的多项式以小于 $a$ 的误差逼近 $f_n$，就必须在 $n+2$ 个节点上严格交替变号，从而有 $n+1$ 个不同零点。这不可能；零多项式恰给出误差 $a$。因此令 $\mathcal H_\alpha$ 表示题面这类函数，则
$$
2^{\alpha-1}(n+1)^{-\alpha}
\le \sup_{f\in\mathcal H_\alpha}E_n(f)
\le (2+3\pi)(n+1)^{-\alpha}.
$$
第二个不等式来自定理 5.4 与 $\omega_f(r)\le r^\alpha$。对于 $\alpha=1$，这个构造也回到命题 5.6。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**解 5.4。** $f$ 是 $1$-Lipschitz，故[第一章练习 1.3](01_bernstein_polynomials_and_uniform_approximation.md#mb-exercise-ch01-ex03)立即给出上界。对下界，令 $\varepsilon_1,\ldots,\varepsilon_n$ 为独立的均匀正负号，$S=\sum_{j=1}^n \varepsilon_j$。正号个数 $K$ 的概率为 $2^{-n}\binom nk$（$K=k$），且 $S=2K-n$。在 $t=1/2$ 处，Bernstein 权重正是这组概率，且 $f(1/2)=0$，所以
$$
(B_nf)(1/2)=\mathbb E|K/n-1/2|=\frac{\mathbb E|S|}{2n}.
$$
展开 $S^2$ 和 $S^4$。只要某个符号的幂是奇数，独立性和均值为零就使该项期望为零。对 $S^2$，只剩 $n$ 项单个符号的平方；对 $S^4$，有 $n$ 项单个符号的四次幂及 $6\binom n2$ 项两个不同符号各取平方，因此
$$
\mathbb E S^2=n,\qquad \mathbb E S^4=n+6\binom n2=3n^2-2n\le 3n^2.
$$
记 $M_j=\mathbb E|S|^j$。对 $|S|^{1/2}|S|^{3/2}$ 和 $|S|\cdot |S|^2$ 分别用 Cauchy–Schwarz，得到 $M_2^2\le M_1 M_3$ 与 $M_3\le\sqrt{M_2M_4}$。故 $M_1\ge M_2^{3/2}/\sqrt{M_4}\ge\sqrt{n/3}$。代回中点的误差即得所需下界。

最后将 $t=(x+1)/2$ 代回 $f$，在 $[-1,1]$ 上得到 $F(x)=|x|/2$，它的连续模至多为 $r/2$。定理 5.4 给出次数不超过 $n$ 的近似多项式；再令 $x=2t-1$，不改变次数，也不改变整段一致误差。这就得到题目所述的 $(2+3\pi)/(2(n+1))$ 上界。于是对这个固定的 $f$，Bernstein 构造本身的误差确为 $n^{-1/2}$ 量级，而最佳误差可以保证不超过常数乘 $n^{-1}$；这里没有断言已经找到了最佳误差的下界。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**解 5.5。** 由引理 5.3 中的系数计算，$|S_m(t)|^2=\sum_j b_j e^{ijt}$。记 $c_k$ 为 $|S_m(t)|^4$ 中 $e^{ikt}$ 的系数。由于 $b_j=b_{-j}$，有 $c_0=\sum_j b_j^2=Z_m$，$c_1=\sum_j b_jb_{j-1}=c_{-1}$。对差平方展开，并利用 $\sum_j b_j^2=\sum_j b_{j-1}^2$，得到
$$
Z_m-c_1=\frac12\sum_j(b_j-b_{j-1})^2.
$$
从 $j=-m+1$ 到 $0$，差为 $1$；从 $j=1$ 到 $m$，差为 $-1$；其余为 $0$。故 $Z_m-c_1=m$。当 $f(x)=x$ 时，$g(\theta)=\cos\theta$。展开 $\cos(\theta-t)$ 后，正弦项的平均为零，余弦项的系数为 $\int\cos t\,J_m(t)\,d\mu(t)=c_1/Z_m$。因此
$$
P_m[f](x)
=\frac{c_1}{Z_m}x
=\left(1-\frac{m}{Z_m}\right)x
=\left(1-\frac3{2m^2+1}\right)x.
$$
最后，积分定义给出线性。$J_m\ge0$、总质量为 $1$，因此 $P_m$ 将非负函数送到非负函数，保持常数，且 $\|P_m[f]\|_\infty\le\|f\|_\infty$。但当 $m\ge2$ 时，非零的一次函数已属于 $\mathcal P_{2m-2}$，其乘子严格介于 $0$ 和 $1$ 之间，没有被 $P_m$ 保留。投影必须在目标子空间上恒等，故 $P_m$ 不是这样的投影。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 若 $m=M$，$f$ 本身是常数，唯一的零误差逼近是 $m$。若 $m<M$，取 $p=(m+M)/2$。对每个 $x$，$m\le f(x)\le M$，故残差绝对值至多 $(M-m)/2$。$f$ 在不同的点分别达到 $m$ 与 $M$，残差便取到等幅的两个相反值。这两个点可按横坐标排序，构成 $n=0$ 的交错。定理 6.4 给出唯一性和误差 $(M-m)/2$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 残差 $r=x^3-3x/4$ 的导数 $r'=3(x^2-1/4)$ 只有两个内点零 $x=\pm1/2$。所以残差的最大、最小值都可从这两点和两端选出。按 $-1,-1/2,1/2,1$ 的次序，残差分别为 $-1/4,1/4,-1/4,1/4$，故全区间的残差绝对值不超过 $1/4$，且这四点给出 $n=2$ 的交错。由定理 6.4，$3x/4$ 唯一最优，误差为 $1/4$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 设 $p$ 为对 $\mathcal P_{2k+1}$ 的最佳逼近，$q(x)=p(-x)$ 也属于该空间。由于 $f(x)=f(-x)$，换元 $t=-x$ 得 $q$ 的全区间误差与 $p$ 一样。由定理 6.4 的唯一性，$q=p$。把多项式按幂展开，等式在整个区间成立，故所有奇数次系数为零，尤其 $\deg p\le2k$（零多项式也属于 $\mathcal P_{2k}$）。更小空间既包含 $p$ 又是原空间的子集，故最优误差不变。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** $p=0$ 的残差全区间绝对值至多 $1$，在 $-1/2,1/2$ 分别取 $-1,1$，构成两点交错。因此唯一最佳常数为 $0$，最小全区间误差为 $1$。在 $-1,0,1$ 三处，残差却都为零；只比较这三处会将误差误报为 $0$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 记 $m=(a+b)/2$、$h=(b-a)/2>0$，令
$$
r(x)=2^{1-n}h^n T_n\!\left(\frac{x-m}{h}\right).
$$
由于 $T_n$ 的首项系数为 $2^{n-1}$，$r$ 是首一 $n$ 次多项式，故 $p=x^n-r\in\mathcal P_{n-1}$。对 $x\in[a,b]$，$(x-m)/h\in[-1,1]$，由余弦表示 $|T_n|\le1$。在 $x_i=m+h\cos((n-i)\pi/n)$、$0\le i\le n$ 这些严格递增的点上，$T_n((x_i-m)/h)=(-1)^{n-i}$。所以 $r$ 在 $n+1$ 点交错达极值，定理 6.4 给出的最小误差为 $2^{1-n}h^n=2^{1-2n}(b-a)^n$。$n=1$ 时也包含在这个论证内。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 作仿射换元 $x=(a+b)/2+(b-a)t/2$，令 $q(t)=p(x)$。则 $q'(t)=(b-a)p'(x)/2$，两函数在各自区间有相同的最大绝对值。由定理 7.3 得
$$
\|p'\|_{\infty,[a,b]}\le \frac{2n^2}{b-a}\|p\|_{\infty,[a,b]}.
$$
在区间内部，$(b-a)^2(1-t^2)/4=(x-a)(b-x)$，故推论 7.2 给出
$$
(x-a)(b-x)|p'(x)|^2+n^2|p(x)|^2\le n^2\|p\|_{\infty,[a,b]}^2 .
$$
特别地，$|p'(x)|\le n\|p\|_\infty/\sqrt{(x-a)(b-x)}$。取 $p(x)=T_n((2x-a-b)/(b-a))$，端点斜率绝对值恰为 $2n^2/(b-a)$，而 $\|p\|_\infty=1$，所以全局界的常数可达到。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 记 $G(x)=(x^2-1)T_n'(x)$。其全部根恰是 $x_0,\ldots,x_n$，互不相同，故 $L_j(x)=G(x)/[(x-x_j)G'(x_j)]$。由本章的微分恒等式，$G'(x)=xT_n'(x)+n^2 T_n(x)$。因此 $G'(1)=2n^2$，在内部节点 $G'(x_j)=n^2(-1)^j$，且 $G'(-1)=2(-1)^n n^2$。对 $j\ge1$，$1-x_j\ne0$，求导并代入 $1$ 得
$$
L_j'(1)=
\begin{cases}
2(-1)^j/(1-x_j),&1\le j<n,\\
(-1)^n/2,&j=n.
\end{cases}
$$
$j=0$ 时，由 $L_0=(x+1)T_n'(x)/(2n^2)$ 得 $L_0'(1)=(2n^2+1)/6$。

这些导数都非零，符号交替，绝对值和等于 $\sum_j(-1)^jL_j'(1)=T_n'(1)=n^2$。若 $\|p\|_\infty=1$ 且 $|p'(1)|=n^2$，则 $\left|\sum_j p(x_j)L_j'(1)\right|\le\sum_j|L_j'(1)|$ 的每一项都必须取到其最大绝对值，且同号相加。因此存在一个共同符号 $\sigma=\pm1$，使 $p(x_j)=\sigma(-1)^j$。次数至多 $n$ 的多项式由这 $n+1$ 个节点值唯一确定，故 $p=\sigma T_n$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 每求一次导数，次数至少降一，所以对 $k\le n$，
$$
\|p^{(k)}\|_\infty\le \left(\frac{n!}{(n-k)!}\right)^2\|p\|_\infty.
$$
对于 $n\ge2$，本章已经得到 $T_n''(1)=n^2(n^2-1)/3$。与二阶上界 $n^2(n-1)^2$ 相除，得到 $(n+1)/(3(n-1))$；$n=2$ 时为 $1$，$n>2$ 时严格低于 $1$。

事实上，对次数上界 $n\ge2$，一阶最优界只可能在端点达到。定理 7.3 的证明在中间段给出了严格小于 $n^2$ 的系数（因 $1-x^2>1/n^2$）；靠端点而不是端点本身时，$|\sin(nt)|<n\sin t$ 对 $0<t<\pi$ 成立。这个严格不等式在 $n=2$ 由 $|\cos t|<1$ 得到，再用正弦加法公式归纳。故若重复的一阶界在二阶上也达到等号，第一次取等迫使 $p$ 经归一化是 $\pm T_n$（对左端用反射和练习 7.2），第二次又须在一个端点取等。上面的比值已经排除了 $n>2$ 的这种可能。单位球面在有限维多项式空间中紧，二阶导数范数可取最大，所以当 $n>2$ 时重复界确实不是最优常数。这里并未先假定二阶的精确最优值。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 写 $x=\cos t$，$0<t<\pi$。则 $T_n(x)=\cos(nt)$、$\sqrt{1-x^2}T_n'(x)=n\sin(nt)$。二者各带相应的系数平方相加，得到 $n^2(\sin^2(nt)+\cos^2(nt))=n^2$，正是带函数值的上界。不带函数值的界在 $\cos(nt)=0$ 时取等，例如 $x=\cos(\pi/(2n))$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** $\|p_n\|_\infty=1/n\to0$，而 $|p_n'(1)|=n$，由 Markov 界知这恰是全局导数范数。在 $x=0$，有 $p_n'(0)=\sin(n\pi/2)$。奇数子列上该值的绝对值为 $1$，所以任何包含 $0$ 的内部区间上的导数上确界都不会趋于零。一致逼近控制的是函数的高度，不控制变化发生的水平尺度。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 角度函数是 $g(t)=|\sin t|^\alpha$。由 $||\sin s|-|\sin t||\le|s-t|$ 和例题 8.2 的幂差估计，$|g(s)-g(t)|\le|s-t|^\alpha$。用定理 8.1 的直接界即得 $E_n(f)=O((n+1)^{-\alpha})$。在右端，$f(1-h)-f(1)=(2h-h^2)^{\alpha/2}$；在左端取 $-1+h$ 得同样差值。除以 $h^{\beta}$，若 $\beta>\alpha/2$，商在 $h\downarrow0$ 时趋于无穷。这判定了端点的普通 Hölder 指数边界，但所给逼近结论仍只是上界，未给出最佳误差的下界或精确常数。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 若 $2^j\le n<2^{j+1}$，由逼近空间嵌套有 $E_n(f)\le E_{2^j}(f)\le A2^{-j\alpha}\le2^\alpha A n^{-\alpha}$。事实上 $n$ 为整数，$n+1\le2^{j+1}$，故同样还有 $E_n(f)\le2^\alpha A(n+1)^{-\alpha}$。取最佳一次多项式 $l(x)=a+bx$，则 $\|f-l\|_\infty=E_1(f)\le A$，且对 $n\ge1$，因 $l\in\mathcal P_n$，$E_n(f-l)=E_n(f)$。连同 $E_0(f-l)\le A$，满足定理 8.1 的全部条件。加回 $a+b\cos t$ 后，常数项不产生增量；另一个增量满足 $|b|\,|\cos s-\cos t|\le |b|\min(|s-t|,2)$，故角度 $\alpha$-Hölder 界还可加上 $2|b|$。若没有 $E_0$ 的控制，任意大的斜率 $b$ 也可能对应 $E_n=0$ 对所有 $n\ge1$，所以不能把这项略去。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 仍作定理 8.1 的分解，先减去最佳常数，取 $g=P_0+\sum_{j\ge0}D_j$。动用第七章的导数界，
$$
\|D_j'\|_\infty\le4A2^{-(\alpha-1)j},\qquad
\|D_j''\|_\infty\le8A2^{(2-\alpha)j}.
$$
第一式说明导数级数一致收敛；对每个部分和从任意固定点积分，取极限，微积分基本定理表明其和恰为 $g'$。对 $g'$ 的增量，取 $J$ 使 $2^{-(J+1)}<\delta\le2^{-J}$。低频 $j<J$ 用第二式乘以 $\delta$，高频 $j\ge J$ 用第一式的两倍，两者的和都被 $C_\alpha A\delta^{\alpha-1}$ 控制；基项 $P_0'$ 的增量为 $O(A\delta)$。对 $\delta>1$ 直接用导数级数给出的 $\|g'\|_\infty=O(A)$，得全角度的 Hölder 界。

因 $g$ 偶且可微，$g'(0)=0$。遂有 $|g(t)-g(0)|\le\int_0^t |g'(s)|ds\le C_\alpha A t^\alpha$ 对 $0\le t\le\pi$ 成立。取 $t=\arccos x$，用定理 8.1 后的距离比较 $t\le(\pi/\sqrt2)\sqrt{1-x}$，便得题给端点界。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 按第五章记 $Q_m(t)=\int g(t-u)J_m(u)\,d\mu(u)$。利用 $J_m$ 偶、积分为 $1$，把它与换元 $u\mapsto-u$ 后的同一表达式取平均，
$$
Q_m(t)-g(t)
=\frac12\int \bigl(g(t-u)-2g(t)+g(t+u)\bigr)J_m(u)\,d\mu(u).
$$
由二阶差假设和引理 5.3，绝对值不超过 $A C_0/(2m)$，其中 $C_0=3\pi/2$。$Q_m$ 偶且次数至多 $2m-2$，取 $m=\lfloor n/2\rfloor+1$ 并换回代数多项式即得 $E_n(f)\le A C_0/(n+1)$。命题 8.3 反过来给出同阶二阶对称差界，在 $|u|>1$ 时可用减去最佳常数后的最大值来延伸。因此临界速率对应的是角度上二阶对称差的线性界，不是普通一阶 Lipschitz 条件。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 令 $P_j$ 为次数至多 $2^j$ 的最佳代数多项式。由定理 7.3，
$$
\|(P_{j+1}-P_j)'\|_\infty
\le (2^{j+1})^2\|P_{j+1}-P_j\|_\infty
\le 8A\,2^{(2-\alpha)j}.
$$
因为 $\alpha>2$，这个级数求和有限，故导数级数在整个闭区间一致收敛。对从 $-1$ 到 $x$ 的积分取极限，$P_j$ 一致趋于 $f$，所以 $f$ 是导数级数之和加上初值的原函数，且在两端有相应的单侧导数。因而 $\|P_J'-f'\|_\infty\le C_\alpha A2^{(2-\alpha)J}$。

对一般 $n\ge1$，取 $J$ 使 $2^J\le n<2^{J+1}$。对任一 $n$ 次以下最佳多项式 $p_n$，$p_n-P_J$ 的次数至多 $n$，而 $\|p_n-P_J\|_\infty\le A((n+1)^{-\alpha}+(2^J+1)^{-\alpha})\le C_\alpha A n^{-\alpha}$。再用一次 Markov 界得 $\|p_n'-P_J'\|_\infty\le C_\alpha A n^{2-\alpha}$。加上二进尺度的导数尾界（$2^J>n/2$），即得所求。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 对 $-1,0,1$，三个基分别是 $t(t-1)/2,\ 1-t^2,\ t(t+1)/2$。在 $0\le t\le1$ 时，只有第一项可能为负，因此绝对值之和是三项之和 $1$ 再减第一项的两倍，即 $1+t-t^2$。由对称性，全区间为 $L_2(t)=1+|t|-t^2$，在 $t=\pm1/2$ 达到最大 $5/4$。在 $t=1/2$ 按基函数符号选误差数据 $(-1,1,1)$，便使该点的误差恰为 $5/4$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** 节点积给权重 $(1/3,-1/2,1/6)$，也可同比放大为 $(2,-3,1)$。在 $t=2$，用原权重时，分母 $1/6-1/2-1/6=-1/2$，分子 $1/6-1/2-5/6=-7/6$，故值为 $7/3$。一个显式多项式是 $p(t)=1+\frac23 t(t-1)$：前两点取 $1$、第三点取 $5$，于是它是唯一插值多项式，在 $2$ 处也取 $7/3$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** 固定 $t$，误差等于 $\sum_j\delta_j\ell_j(t)$；Cauchy–Schwarz 不等式给精确增益 $G_2(t)=(\sum_j\ell_j(t)^2)^{1/2}$。取 $\delta=(\ell_0(t),\ldots,\ell_n(t))/G_2(t)$ 时范数为 $1$ 并达到上界。该分母非零，因为基函数和为 $1$。节点处只有一个基函数为 $1$，故增益恰为 $1$。一般有 $G_2(t)\le L_n(t)$，因为欧氏范数不超过各分量绝对值之和。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** 写仿射变换 $\psi(t)=a t+b$，$a\ne0$。每个基函数的因子 $(\psi(t)-\psi(x_k))/(\psi(x_j)-\psi(x_k))$ 等于 $(t-x_k)/(x_j-x_k)$，故 $L_n^{\mathrm{new}}(\psi(t))=L_n(t)$。因为 $\psi$ 把原区间双射到新区间，两边最大值相同。对搬过去的函数 $f\circ\psi^{-1}$，搬过去的多项式 $p\circ\psi^{-1}$ 仍在相应 $\mathcal P_n$ 中，且一致误差保持不变；反过来也有这个多项式的一一对应，所以取下确界后 $E_n$ 不变。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** $f-I_n f$ 的首项系数仍为 $c$，因为 $I_n f$ 次数至多 $n$；差在所有节点上为零。因此它恰为节点积 $W$ 的 $c$ 倍。对三等距点，$W=t^3-t$，由求导其绝对值最大为 $2/(3\sqrt3)$，取在 $t=\pm1/\sqrt3$。对 $T_3$ 的零点，首一节点积是 $T_3/4=t^3-\tfrac34t$，最大模为 $1/4$，严格更小。第三章的首一极值结论还说明后一个值不是只在这两组节点中较小。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**10.1** 三角度为 $\pi/6,\pi/2,5\pi/6$。由（10.2）在 $t=1$ 的表达，
$$
L_2(1)=\frac13\left(\cot\frac{\pi}{12}+\cot\frac{\pi}{4}+\cot\frac{5\pi}{12}\right)
=\frac13\big((2+\sqrt3)+1+(2-\sqrt3)\big)=\frac53.
$$
而任一节点处只有一个基函数取 $1$，其余为零，所以 $L_2=1$。端点不是节点，因此可比节点处的放大率大。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**10.2** 节点积是 $W=2^{1-N}T_N$，因为两边零点相同且首项都为一（第三章的 Chebyshev 递推给 $T_N$ 的首项系数 $2^{N-1}$）。于是
$$
\frac1{W'(x_j)}=\frac{2^{N-1}}{N}(-1)^j\sin\theta_j.
$$
式（9.2）允许约去统一的因子 $2^{N-1}/N$，所以只保留 $(-1)^j\sin\theta_j$ 即可。不能只约去某些节点各自的非零因子，否则会改变权重之间的比例。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**10.3** $|W(1/2)|=15/16$。四个分母 $|1/2-j|j!(3-j)!$ 按节点次序为 $3,1,3,15$，故四基函数的绝对值是 $5/16,15/16,5/16,1/16$。因此 $L_3(1/2)=13/8$，给出 $\Lambda_3^{\rm eq}\ge13/8$。式（10.3）在 $n=3$ 给 $4/(3\cdot4)=1/3$，只是一条便于处理任意阶的粗下界（在这个小例子中甚至不及普遍下界 $1$）。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**10.4** 由（9.1）和定理 10.1，含噪误差被常数倍的
$$
A\rho^{-N}\log(N+1)+\delta_N\log(N+1)
$$
控制。第一项指数趋零，第二项按假设趋零，所以一致收敛到 $f$。无噪时只有第一项。对固定 $1<\rho'<\rho$，数列 $\log(N+1)(\rho'/\rho)^N$ 有界，因其甚至不超过 $N(\rho'/\rho)^N$。所以 $\rho^{-N}\log(N+1)=O((\rho')^{-N})$，得到较慢但仍指数型的上界。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**10.5** 由命题 10.4 取一个 $h$ 使 $\sup_n\|I_nh\|_\infty=\infty$。任取 $g\in C(J)$ 及指定的正误差容许值。若 $g$ 本身已具无界插值范数，它在该邻域中即可作例子。若 $\sup_n\|I_ng\|_\infty<\infty$，则对任意非零但足够小的 $\epsilon$，$g+\epsilon h$ 落在该邻域；若这一新函数也有有界的插值范数，线性性相减会使 $\sup_n\|I_nh\|_\infty<\infty$，矛盾。故坏函数稠密。另一方面，任何固定多项式从足够高次数开始都被完全再现，且第一章给多项式在一致范数下稠密。因此收敛函数也稠密。稠密只要求每个非空开球里至少有一个这样的点，两种互斥行为都可以在同一开球内发生。

</div>


## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

设 $Q=1+qz$。三次系数必须消失，故 $1/6+q/2=0$，给 $q=-1/3$。截取 $Qe^z$ 的零到二次得 $P=1+\frac23 z+\frac16z^2$；所求有理式为
$$
R(z)=\frac{1+\frac23 z+\frac16z^2}{1-\frac13z}.
$$
$Qe^z-P$ 的四次系数为 $1/24-(1/3)(1/6)=-1/72$。因 $1/Q$ 的常数项为一，$e^z-R(z)$ 也以 $-z^4/72$ 开头。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

已知 $f=z-z^2/2+z^3/3+O(z^4)$。令 $Q=1+qz$，二次消失要求 $-1/2+q=0$，故 $Q=1+z/2$，$P=z$。展开得到
$$
R(z)=z-\tfrac12z^2+\tfrac14z^3+O(z^4).
$$
因此三次系数比原函数的三次系数小 $1/3-1/4=1/12$，而前两次及常数项准确相同。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

若 $Q=1+qz$，则 $Q(1+z^3)$ 的三次系数总是一，不能由次数至多二的 $P$ 消除，故不可能有四阶消失。未归一化时取 $Q=z,P=z$，有 $Qf-P=z^4$。但两者约去 $z$ 后变成 $Q=1,P=1$，误差变为 $z^3$，只剩三阶消失，达不到原型要求的四阶。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

因为 $f$ 自己的分子、分母次数均为一，它给出一个 $[2/2]$；定理 11.3 保证所有其他满足条件的对给同一有理函数。交叉相乘得 $(1-z)P=(1+z)Q$，而 $1-z,1+z$ 互素，所以 $Q=(1-z)L,\ P=(1+z)L$。次数限制和 $Q(0)=1$ 要求 $L=1+az$（允许 $a=0$）。每个这样的 $L$ 都给零误差，穷尽所求。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

若 $(P(z),Q(z))$ 逼近偶函数 $f$，则 $(P(-z),Q(-z))$ 满足同一型条件；由定理 11.3，$R(z)=R(-z)$，故 $R$ 为偶函数。对 $\cosh z$ 取 $Q=1+q_1z+q_2z^2$。三次、四次消失分别要求 $q_1/2=0,\ 1/24+q_2/2=0$。故 $Q=1-z^2/12$、$P=1+5z^2/12$。五次因偶性为零，六次系数为 $1/720-(1/12)(1/24)=-1/480$。除以 $Q$ 后首项不变，所以 $f-R=-z^6/480+O(z^8)$。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

一节点时 $p_1=x-\frac12$，因为均匀测度的总质量为一、均值为 $1/2$；唯一权为一，故 $R_1=1/(1-z/2)$。二节点时，$\int_0^1p_2=1/3-1/2+1/6=0$，$\int_0^1xp_2=1/4-1/3+1/12=0$，确为首一正交多项式。其两根 $\frac12(1\pm1/\sqrt3)$ 对称于 $1/2$，对 $1,x$ 精确迫使两权都是 $1/2$。以两根的和为一、积为 $1/6$ 通分得
$$
R_2(z)=\frac{1-z/2}{1-z+z^2/6}.
$$

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

由于 $Q_n(0)=1$、积分核在零点为一，(12.2) 的首项为 $z^{2n}\int p_n^2\,\mathrm d\mu$，其系数正。直接看 Taylor 系数，误差在 $2n$ 次是
$$
\int x^{2n}\,\mathrm d\mu-\sum_i W_i x_i^{2n}.
$$
$p_n$ 首一，所以 $x^{2n}-p_n^2$ 次数低于 $2n$，其连续积分和求积值相等。$p_n^2$ 又在每个节点为零，故这个差等于 $\int p_n^2\,\mathrm d\mu$，与公式一致。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

设 $q_0=1$、$Q(z)=\sum_{j=0}^n q_j z^j$，则 $p(x)=\sum_{j=0}^n q_j x^{n-j}$ 是首一 $n$ 次多项式。代 $m=n-1$ 入 (11.2)，待消失的系数位置为 $n+\ell$，$0\le\ell<n$。该系数为
$$
\sum_{j=0}^n q_j\mu_{n+\ell-j}
=\int x^\ell \sum_{j=0}^nq_j x^{n-j}\,\mathrm d\mu
=\int x^\ell p(x)\,\mathrm d\mu .
$$
因此消失条件逐项就是所述正交条件。反向只需让分子等于 $QF$ 的 $n-1$ 阶截断，就得到同一型 Padé 对。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

若节点为 $\xi_i$，质量为 $w_i>0$，则 $F=\sum_{i=1}^k w_i/(1-z\xi_i)$。通分即得分子次数至多 $k-1$、分母次数 $k$ 且常数项为一，因它本来就等于目标函数，所以是零误差的 $[k-1/k]$ 逼近。若 $n>k$，非零低次多项式 $v(x)=\prod_{i=1}^k(x-\xi_i)$ 的次数小于 $n$，却有 $\int v^2\,\mathrm d\mu=0$，此时低次 Gram 矩阵不再可逆。事实上每个 $v$ 乘上任意首一 $n-k$ 次多项式都在节点为零，故都满足所需的正交条件，体现了不唯一。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

代入 $z=-s$，分母为 $Q_n(-s)^2=\prod_i(1+s x_i)^2$，且积分中的 $1+sx$ 也介于 $1$ 与 $1+s$。因此
$$
\frac{s^{2n}}{(1+s)^{2n+1}}\int p_n^2\,\mathrm d\mu
\ \le\ F(-s)-R_n(-s)\
\le\ s^{2n}\int p_n^2\,\mathrm d\mu .
$$
两边分别同时用所有分母的上界、下界。这个粗夹逼保留了正误差及 $s\to0$ 的正确阶，但未必在 $s$ 固定很大时定量尖锐。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**1.** $p_j=x^2$ 不变，且 $\|q_j-x^2\|_\infty=1/j$，故两个极限都为 $x^2$。约去共同因子后是函数一，但每个 $j$ 在 $x=0$ 的比值为零，故到常函数一的最大误差至少一。不能仅凭分子与分母各自一致收敛，就自动宣布比值也一致收敛；分母在极限中可能生出零点。存在性定理传递的是 $|p_j-fq_j|\le E_j q_j$，不是比值的一致收敛。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**2.** 既约次数为 $(0,1)$，所以 $d=\min(2,1)=1,\ D=2+2-1=3$，所需点数是五。$T_4$ 在 $[-1,1]$ 由 $T_4(\cos\theta)=\cos(4\theta)$ 给出模长不超过一，并在 $\cos(j\pi/4)$ 的五个点交替为正负一。将其由 $t=2x-1$ 搬到 $[0,1]$，便是 $f-r$ 的五点交错。定理 13.3 给最佳性及唯一性。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**3.** 零函数的既约分母可取一，特殊情形给 $D=m=1$，因此只需三个交错点。$T_2(2x-1)$ 在 $x=0,1/2,1$ 分别为 $1,-1,1$，最大绝对值是一，所以零函数最佳且唯一。任何另一候选 $p'/q'$ 相对零的分子仍只是次数至多一的 $p'$，正分母不能帮它多变号；这正是交错点没有随 $n$ 增加的原因。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**4.** 新近似是 $(x+\epsilon)/(2+x)$，新误差 $x-\epsilon/(2+x)$ 的导数为 $1+\epsilon/(2+x)^2>0$。端点误差分别为 $-\epsilon/2,\ 1-\epsilon/3$；若 $0<\epsilon<1$，最大绝对值为 $1-\epsilon/3<1$，严格优于旧误差一。这里正的常数差分子已经能在唯一的正极值附近降低误差。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**5.** 取 $u=x,\ v=x+1$，则 $x(1+x)-(1+x)=x^2-1$，两者次数均不超过一。扰动后
$$
r_\epsilon=\frac{1+\epsilon x}{(1+\epsilon)(1+x)},\qquad
r_\epsilon-r=\frac{\epsilon(x^2-1)}{(1+\epsilon)(1+x)^2}
=\frac{\epsilon(x-1)}{(1+\epsilon)(1+x)}.
$$
对例如 $|\epsilon|<1/2$，新分母处处正。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**1.** 两端点的原分母值各为 $3/16$，故将 $q$ 乘 $8/3$ 后，两值各为 $1/2$，和为一；分子仍为零，网格误差零的线性不等式都成立。但 $q(1/2)=-1/16$（缩放前），原分母在 $1/4,3/4$ 还为零，故这个候选分母不在全区间严格正。把零分子约简成合法零函数可能碰巧可行，不会把这份网格分母证书升格为正性证明。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**2.** 二阶系数 $b_k=1/3-k/2+k(k-1)/2$ 给 $\bigl(1/3,-1/6,1/3\bigr)$；但配方 $q=(x-1/2)^2+1/12$ 显示真实最小值为 $1/12$。五阶系数由
$$
b_k=\tfrac13-\tfrac{k}{5}+\tfrac{k(k-1)}{20}
$$
给 $\bigl(1/3,2/15,1/30,1/30,2/15,1/3\bigr)$。因 Bernstein 基是非负分配，直接证出 $q\ge1/30$，虽不如真实最小值紧。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**3.** 误差为 $x^2/(1+x)$，三个网格值是 $0,1/6,1/2$，网格最大误差 $1/2$。取 $\delta=1,P_0=P_1=Q_1=L_f=1$ 与 $\eta=1/4$，命题给 $1/2+3/4=5/4$。直接计算误差导数 $1-(1+x)^{-2}$，在该区间介于零与 $3/4$ 之间，所以用同一网格可得更紧的 $1/2+3/16=11/16$。误差其实单调递增，最大就在端点，为 $1/2$；两个证书都有效，只是没有用上这一点。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**4.** 设常分子为 $p$。网格在左端要求 $p\le(-1+\varepsilon)q(0)\le0$，在右端要求 $p\ge(1-\varepsilon)q(1)\ge0$，所以 $p=0$。由于系数 $-1+\varepsilon$、$1-\varepsilon$ 均非零，两端分母值都要为零，与归一化矛盾。故任何合法逼近误差至少一；若 $|f|\le1$，取零函数达到一，最佳误差为一。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**5.** 由单项式变换式，
$$
b_{k,N}=1+\frac{k}{N}-\frac{k(k-1)}{N(N-1)}
=1+\frac{k(N-k)}{N(N-1)}\ge1.
$$
求一般 $q$ 时，每个 $b_{k,N}$ 是该多项式原系数的线性组合，故 $b_{k,N}\ge1$ 是线性不等式。这里展开只是同一个二次多项式的恒等改写；在拟合问题里若原未知系数仍仅有零至二次，就不会因为用了 $N$ 阶基而增加分母次数。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解。** (15.4) 给
$$
\operatorname{dist}(x,\operatorname{span}\{1,x^2\})^2
=\frac13\left(\frac12\right)^2\left(\frac{-1}{4}\right)^2=\frac1{192}.
$$
直接设投影为 $a+b x^2$，余项与 $1,x^2$ 正交，给 $a+b/3=1/2$ 及 $a/3+b/5=1/4$。解得 $a=3/16,b=15/16$。$\langle x,a+bx^2\rangle=a/2+b/4=21/64$，它等于投影的平方范数；将其从 $\|x\|_2^2=1/3$ 扣除，同样得 $1/192$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解。** 取 $q=-1/4$，(15.4) 的前因子为 $2$。指数 $0,1/2$ 的比分别为 $(-1/4)/(3/4)=-1/3$ 和 $(-3/4)/(5/4)=-3/5$。因此平方距离为 $2(1/3)^2(3/5)^2=2/25$。若改成 $q=-1/2$，则 $\int_0^1|x^{-1/2}|^2\,dx=\int_0^1x^{-1}\,dx$ 发散，目标不在 $L^2[0,1]$，已不是同一个 Hilbert 投影问题。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解。** 取 $q=0$，(15.4) 的距离本身（平方根）为
$$
\prod_{j=1}^n\frac{j}{j+1}=\frac1{n+1}.
$$
它趋零，说明即使每个逼近函数都在零点等于零，平方积分也容许在端点附近留误差。但每个有限幂组合的端点值仍恰为零，所以它与常数一在该点的绝对误差为一，一致误差必至少为一。零函数给出了恰为一的误差。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解。** 对 $q=1$，距离是 $1/\sqrt3$ 乘 $\prod_{j=1}^n (1-t_j)$，这里 $t_j=3/(2^j+2)$。首因子为 $1-3/4=1/4$；从 $j=2$ 开始 $t_j\le1/2$，而 $\sum_{j\ge2}t_j\le3\sum_{j\ge2}2^{-j}=3/2$。因此尾部每一个有限乘积都至少是 $\exp(-2\sum_{j\ge2}t_j)\ge e^{-3}$。综合给得统一下界 $e^{-3}/(4\sqrt3)>0$。所有有限幂组合都落在某个这样的前缀空间内，故这个下界适用于整个并集的距离。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解。** 只看 $cj>q$ 的尾部，其距离乘积的每项为 $1-t_j$，其中 $t_j=(2q+1)/(cj+q+1)=(2q+1)/(cj)+O(j^{-2})$。因 $\sum t_j^2$ 收敛，而 $\sum_{j=1}^n1/j=\log n+O(1)$，
$$
\log\left(\prod_{j=1}^n\left|\frac{q-cj}{q+cj+1}\right|\right)
=-\frac{2q+1}{c}\log n+O(1).
$$
未进入尾部的有限项和 (15.4) 的平方根常数都严格为正且与 $n$ 无关；指数化后得到距离介于两个正的常数倍 $n^{-(2q+1)/c}$ 之间。如果某个指数恰等于 $q$，距离会提前消失，正是题意排除的情形。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解。** $\sum_{j\ge1}(2j)^{-1}$ 发散，由定理 16.3，加入常数后在 $[0,1]$ 上的闭包是整个 $C[0,1]$。也可令 $g(y)=f(\sqrt y)$，它仍在 $[0,1]$ 连续；对 $g$ 作普通多项式逼近，再把 $y=x^2$ 代回，得到偶数次幂组合且误差不变。若区间变为 $[-1,1]$，任一这样的组合在 $1$ 与 $-1$ 取同一个值 $a$。由 $|a-1|+|a+1|\ge2$，两处误差至少一个不小于一，故一致误差也不小于一。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解。** 在 (16.2) 取 $q=1,\lambda_j=2j$，前置常数恰为一。乘积化为
$$
\prod_{j=1}^n\frac{2j-1}{2j}
=\frac{(2n)!}{(2^nn!)^2}=\frac{\binom{2n}{n}}{4^n}.
$$
由 Stirling 公式，它渐近于 $1/\sqrt{\pi n}$。积分构造的某个幂组合因而有 $O(n^{-1/2})$ 的一致误差。这只计算了有证明的上界；它没有为最佳一致误差提供同阶下界，也没有宣称投影再积分是最优的一致逼近。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解。** 忽略 $j=1$ 后，$\log j\le \log(j+1)\le\log j+\log 2\le2\log j$。于是两列倒数分别与 $1/(j\log j)$ 和 $1/(j(\log j)^2)$ 同阶。比较积分，令 $u=\log x$：前者给 $\int du/u$ 而发散，后者给 $\int du/u^2$ 而收敛。两列的任何有限前缀都只给若干有限项，不改变判定。所以加入常数后，第一列在 $C[0,1]$ 一致稠密，第二列不稠密。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解。** 正指数为 $j^2$，其倒数和收敛；$q=2$ 不在指数表内。由第十五章的距离乘积，即使加进 $0$ 指数，$x^2$ 到 $V$ 仍有正距离。设 $h=x^2-P_Vx^2$，这里 $P_V$ 是 Hilbert 空间中对闭线性子空间的投影。则 $h\ne0$ 且与每个允许的幂正交，$\langle h,x^2\rangle=\|h\|_2^2>0$。对任一有限组合 $p$，
$$
\|x^2-p\|_\infty\|h\|_1
\ge|\langle h,x^2-p\rangle|=\|h\|_2^2 .
$$
$h$ 在长度为一的区间上绝对可积，且 $\|h\|_1>0$，所以 $\|h\|_2^2/\|h\|_1$ 是所求正下界。这种见证说明不稠密不仅是某次拟合选错了参数。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解。** 删去有限多个正指数相当于从倒数和中扣去有限个有限正项，级数仍发散，剩余指数继续趋向无穷。由定理 16.3，剩余幂组合仍在 $C_0[0,1]$ 中稠密。若原来还单独加入常数，则保留常数时 $C[0,1]$ 的稠密性也不变；一旦把它删掉，剩余的每个组合在零点都为零，而评价 $f\mapsto f(0)$ 对一致范数连续，闭包也只能含端点为零的函数。它当然不含常数一。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** 频率 $0,3$ 完全保留，频率 $4,5$ 分别乘 $2/3,1/3$，频率 $6$ 丢掉，故得到 $1+2\cos(3\theta)+2\cos(4\theta)-2\cos(5\theta)$。拉回 $x=\cos\theta$ 后恰为 $1+2T_3(x)+2T_4(x)-2T_5(x)$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** $T_n$ 本身在 $\mathcal P_n$ 中，所以 $E_n(f)=0$。不过 $g=\cos(n\theta)$ 经 Fejér 平均后乘数是 $1-n/m$，故误差范数为 $n/m>0$。对这个 $f$，任何有限常数乘 $E_n(f)$ 都给零，不能成立。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** 由次数约束 $m-1\le23$，故 $m\le24$。由 $2m/(m-n)\le4$，得 $n\le m/2$。因此 $n$ 最大为 $12$，由 $m=24,n=12$ 取到。此时输出至多 $23$ 次，再现至多 $12$ 次，并按 $E_{12}$ 衡量误差。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 这些 Fourier 系数绝对可求和，原函数等于其一致收敛的级数（两者系数一致，差函数由三角多项式稠密性为零）。误差的 $|k|\le n$ 项全零，外侧乘数 $|1-v_{n,2n}(k)|\le1$。故误差范数不超过
$$
2C\sum_{k=n+1}^{\infty}\rho^{-k}
=\frac{2C}{\rho-1}\rho^{-n}.
$$
偶化和拉回不改变一致范数，故这也是真正的代数逼近误差界。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** $V_{1,2}$ 正好保留 $k=0,\pm1$ 而消去其余频率，卷积核为 $1+2\cos u$，在 $u=\pi$ 为 $-1$。由定理 17.3 的范数论证（这里就是 $D_1$），其范数为归一的绝对积分。在 $[0,\pi]$ 上的换号点是 $2\pi/3$，把积分按该点拆开，正区积分为 $2\pi/3+\sqrt3$，负区绝对积分为 $\sqrt3-\pi/3$，所以范数是 $1/3+2\sqrt3/\pi$。它严格小于一般界 $3$，却仍大于一。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1。** $T_2(x)=2x^2-1$，所以 $f=2+T_1+T_2$。$N=m+n=6$，其三个模式均精确再现，输出仍为 $2+T_1+T_2$。六个角位置中 $j$ 与 $6-j$ 给同一余弦，独立位置对应 $j=0,1,2,3$ 四个代数点，即 $1,1/2,-1/2,-1$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2。** $\cos(2\theta_j)$ 的两个指数各有系数 $1/2$，按模五同余复制；在输出频带 $|k|\le3$ 内，$k=\pm2,\pm3$ 的离散系数都是 $1/2$，其它为零。滤波乘数在 $\pm2$ 为一，在 $\pm3$ 为 $(4-3)/(4-2)=1/2$，故输出为 $\cos2\theta+(1/2)\cos3\theta$，即 $T_2+\tfrac12T_3$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3。** 取 $T_N$，在每个角节点上的值为 $\cos(N\cdot2\pi j/N)=1$。常数一与 $T_N$ 不同，但确定性的重建算法只能从相同的数据返回相同输出，不能同时精确等于这两者。即使允许随机，也不能以概率一分别输出两个不同的函数，因为在相同数据下其输出分布相同。这里是信息丢失，而不是某个滤波实现的舍入误差。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4。** 需要 $30\ge N\ge3n$，所以最大可保证 $n=10$，取 $m=20,N=30$。总误差上界为 $4(10^{-3})+3(2\cdot10^{-4})=4.6\cdot10^{-3}$。这同时涵盖了从次数十的近最佳误差与观测噪声带来的两部分，且输出次数至多十九。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5。** 将双侧尾部用等比和控制：
$$
2\sum_{|k|\ge N-m+1} C\rho^{-|k|}
=4C\sum_{k=N-m+1}^\infty\rho^{-k}
=\frac{4C}{\rho-1}\rho^{-(N-m)}.
$$
当 $N\ge2m-1$ 时，每个别名频率最多贡献一次，外面的系数 $2$ 可减半，最终常数 $4C/(\rho-1)$ 变为 $2C/(\rho-1)$。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** $M_2(x)$ 等于 $[-1/2,1/2]$ 与 $[x-1/2,x+1/2]$ 的重叠长度，故为 $(1-|x|)_+$。对 $x\ge0$，
$$
M_3(x)=\int_{x-1/2}^{x+1/2}(1-|v|)_+\,dv .
$$
若 $0\le x\le1/2$，在零点拆开积分，得 $3/4-x^2$；若 $1/2\le x\le3/2$，只对 $[x-1/2,1]$ 积分，得 $(3/2-x)^2/2$；更大处为零。负半轴由偶对称得到。两个公式在 $x=1/2$ 的值均为 $1/2$，斜率均为 $-1$；到 $x=3/2$ 值和斜率都趋零，和零延拓匹配。由对称性负半轴也衔接。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 在 $0\le t\le1$，权重 $1-t,t$ 分别放在零和一，因此 $D_0=1$、$D_1=(1-t)(-t)+t(1-t)=0$；二次矩为 $(1-t)t^2+t(1-t)^2=t(1-t)$。在 $t=1/4$ 得 $D_2=3/16$，在 $t=1/2$ 得 $1/4$。二者已经不同，都不等于将 $m=2$ 错代入 $m/12$ 得到的一周期平均 $1/6$；该常数公式需要至少三阶。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 在 $t=0$ 时格点 $-1,0,1$ 权重是 $1/8,3/4,1/8$（其他为零）。权重和一，左右一次矩抵消，二次矩为 $1/8+1/8=1/4$。在 $t=1/2$ 时只有格点 $0,1$ 的非零权重，各为 $1/2$；偏移为 $\pm1/2$，所以 $D_0=1$、$D_1=0$、$D_2=(1/2)(1/2)^2+(1/2)(1/2)^2=1/4$。两个例子相同的是中心矩，而不是权重分布。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** $M_4(x)=B_4(x+2)$，故只需在二、三、四代入 (19.2)：
$$
B_4(2)=\frac{8-4}{6}=\frac23,\qquad
B_4(3)=\frac{27-4\cdot8+6}{6}=\frac16,\qquad
B_4(4)=\frac{64-4\cdot27+6\cdot8-4}{6}=0.
$$
由对称性，在整数格点处只有零和正负一有非零权重，和为 $2/3+2(1/6)=1$，二次矩为 $2(1/6)=1/3=4/12$。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 两点相对位移为 $-s,1-s$、相应权重为 $1-s,s$，所以
$$
D_3^{(2)}(t)=(1-s)(-s)^3+s(1-s)^3=s(1-s)(1-2s).
$$
换 $s$ 为 $1-s$ 恰变号，故一周期积分为零。但 $s=1/4$ 时值为 $3/32$，所以不是恒零。核的对称性只保证把读取位置反向后离散三次矩反号；若读取位置不在两个对应格点的对称中心，核对称不代表每对离散权重能抵消。定理还需要下一次卷积中的整周期平均。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 四阶核的中心矩是 $D_1=D_3=0$、$D_2=1/3$，所以将 $kh=x+(kh-x)$ 展开，
$$
Q_h(x^2)=x^2+h^2/3,\qquad Q_h(x^3)=x^3+3x h^2/3=x^3+h^2 x .
$$
中心二阶差分对这两项分别给 $2h^2$ 和 $6 h^2x$。乘 $m/24=1/6$ 后得到 $h^2/3$ 与 $h^2x$；二者分别是常数与一次式，$Q_h$ 不改它们，因此在修正中正好抵消相应偏差，重现原二次式和原三次式。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 在零点，未修正的权重只有三个：$1/6,2/3,1/6$，在格点 $-h,0,h$。每个原权重再乘格点修正系数 $-1/6,4/3,-1/6$ 放到三个相邻样点。合并后从 $-2h$ 到 $2h$ 为
$$
(-1/36,\quad 1/9,\quad 5/6,\quad 1/9,\quad -1/36).
$$
权重和 $5/6+2/9-1/18=1$，二次矩 $2(h^2/9-4h^2/36)=0$，绝对值和 $5/6+2/9+1/18=10/9$。中间权重增大、最外圈变成负权正是二次矩消失的原因。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 设规则的有限系数为 $a_k$。重现 $1$ 和 $x$ 分别给 $\sum_k a_k=1$、$\sum_k a_k kh=x$。若还重现二次式，则
$$
\sum_k a_k(kh-x)^2=x^2-2x\cdot x+x^2=0 .
$$
假如所有系数均非负，其中至少有一个严格为正；因 $x$ 不是格点，相应的平方为正，故和严格为正，矛盾。由此至少一个权重必须为负，论证与核或样条次数无关。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 上题给 $2h$ 权重为 $-1/36$，单点读数上升 $\eta$ 会使输出下降 $\eta/36$。若五个误差可独立选择，三角不等式给绝对变化至多 $(10/9)\eta$；把每个误差取成 $\eta$ 乘该权重的符号，所有项同号，正好达到这个界。若反号则达到负的同样幅度。这里用的是某一点合并后的准确权重和，不是定理给整个曲线的统一上界。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 中心样点的四次式值为零；两侧一格是 $h^4$，两侧两格是 $16h^4$。由习题 20.2，
$$
\widetilde Q_hP(0)-P(0)=2h^4(1/9-16/36)=-\tfrac23 h^4.
$$
若 $f=x^4$ 于 $[-r,r]$，且在外面经一个光滑截断成为紧支撑函数，那么 $h<r/2$ 时五个参与样点和零点仍与 $P$ 取同样的值，误差完全相同。因而即使对这一固定的光滑紧支撑函数，也不可能用与 $h$ 无关的常数把误差控制为 $O(h^{4+\varepsilon})$（任意 $\varepsilon>0$）。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

读数增量为 $\eta\delta_0$，逆卷积给系数增量 $\delta c_j=\eta g_j$。按次序五项为
$$
 \sqrt3\eta(q^2,-q,1,-q,q^2).
$$
第 $r$ 格的绝对值是 $\sqrt3\eta q^{|r|}$。矩阵 $A$ 的三个非零对角只描述从系数到节点数据的局部关系，并未使逆卷积也有有限支撑。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

系数改变量是 $\eta g_{j-k}$。在 $t=x/h$ 处，只有 $|t-j|\le2$ 的系数可能有非零权重。因此在 $|t-k|\ge2$ 时，每个活跃 $j$ 满足 $|j-k|\ge|t-k|-2$，而 $0<q<1$，故 $|\eta g_{j-k}|\le\sqrt3|\eta|q^{|t-k|-2}$。用非负 $B$ 权重且和为一，求和即得界。若 $x$ 是任一其它节点，插值要求该节点仍等于原读数，实际变化严格为零；此时符号不同的几个系数正好抵消。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

模 $2$ 意义下任一格的左右邻点是同一格，但二者在方程中各出现一次。所以
$$
 4c_0+2c_1=6y_0,\qquad 2c_0+4c_1=6y_1,
$$
解为 $c_0=2y_0-y_1,\ c_1=2y_1-y_0$。数据 $(1,-1)$ 变成 $(3,-3)$，最大范数从 $1$ 到 $3$，故上界可达。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

$N=3$ 时余弦值为 $1,-1/2,-1/2$，故特征值为 $1,1/2,1/2$，对称正定矩阵的欧氏范数条件数为 $2$。令 $J$ 为全一矩阵，则 $A=\tfrac12 I+\tfrac16 J$，利用 $J^2=3J$ 直接相乘验证
$$
 A^{-1}=2I-\frac13 J.
$$
其对角为 $5/3$、两个非对角为 $-1/3$，每行绝对值和为 $7/3$。以指定一行的系数符号为读数即可取到该行绝对值和，故 $\ell^\infty$ 放大率为 $7/3$，不能和欧氏范数条件数混用。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

写 $r=-q^{-1}$，有 $r^2+4r+1=0$，所以对 $c_j=r^j$，(21.1) 的每一项等于零，样条穿过全体零数据。由 $B$ 的分段式可得 $B'(0)=B'(\pm2)=0$、$B'(1)=-1/2$、$B'(-1)=1/2$。于是该样条在 $x=0$ 的导数为 $(c_1-c_{-1})/(2h)=(r-r^{-1})/(2h)\ne0$，因而不是零函数。并且移位得到 $s(x+jh)=r^j s(x)$；选一点 $s(x)\ne0$ 后向右移，绝对值因 $|r|>1$ 而趋于无穷。这并未违反有界样条的唯一性。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

由 (22.1)，$t=1/4,3/4$ 的值相等，均为 $1+3\sqrt3(1+q)/16$；在 $1/2$ 则为 $1+\sqrt3(1+q)/4=(1+3\sqrt3)/4$。这三个值都小于 $3$。在正中选节点误差 $\eta_k=\epsilon\operatorname{sgn}\ell_k(1/2)$（零权可随意），输出改变 $\sum_k\eta_k\ell_k(1/2)=\epsilon\Lambda(1/2)$，正好达到最坏界。要达的是一行**曲线**权重的符号，而不是逆矩阵中某一行系数权重的符号。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

$\mathcal I_1 y(1/2)=\sum_k(-1)^k\ell_k(1/2)$。对称关系给 $\ell_{1-k}(1/2)=\ell_k(1/2)$，而 $(-1)^{1-k}=-(-1)^k$，所以 $k$ 与 $1-k$ 的项成对抵消。绝对可和保证这样重排是合法的；整数平移将结论搬到其他格中。此数据确实给 $c_j=3(-1)^j$，但最大曲线误差需要别的符号序列，且交替数据在每格正中反而为零。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

每个系数的截断误差绝对值不超过
$$
 M\sum_{|j|>R}|g_j|
 =\frac{2\sqrt3\,M\,q^{R+1}}{1-q}.
$$
乘以非负且和为一的 $B$ 权后，相同界对每个读点成立。截断通常不精确穿点：例如取数据 $y=\delta_0$，截断后在第 $R+1$ 个节点的输出等于 $g_R/6\ne0$（在 (21.1) 中仅左邻系数还保留），而那一节点的原始数据是零。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

对多项式增长的序列，绝对收敛允许将三项的 $A$ 与 $g*$ 交换，故由 $Ag=\delta_0$ 有 $g*(Ac)=c$。直接计算 $(A j^4)_j=j^4+2j^2+1/3$、$(A j^2)_j=j^2+1/3$，代回确有 $Ac=(j^4)_j$。令 $s$ 为由此得到的插值曲线。因 $c$ 和 $B$ 都是偶对称的，$s'(0)=0$；穿点给 $s(0)=0,s(1)=1$。又由 $B'(-1)=1/2,B'(1)=-1/2$，在 $1$ 处有 $s'(1)=(c_2-c_0)/2=4$。于是 $s(t)-t^4$ 是首系数为 $-1$ 的四次式，并在 $0,1$ 两端各有一个双重根；所以它恰为 $-t^2(t-1)^2$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

记 $\Lambda_*=(1+3\sqrt3)/4$。最坏噪声预算为 $\Lambda_*\epsilon$，光滑项的上界是 $(137/24)8h^4=137h^4/3$。因此取
$$
 h\le (3\Lambda_*\epsilon/137)^{1/4}
$$
就达到所问预算。进一步减小 $h$ 可以让光滑项更小，但由该界不能降低与 $h$ 无关的最坏噪声项。事实上每个读数都带同一个非零仪器偏移时，算法因保持常数，会把该偏移完整留在曲线上。

</div>

## 第二十三章　Bernstein 保形与导数逼近

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** 一阶差为 $1,2,3$，二阶差为 $1,1$。若 $K\sim\mathrm{Bin}(2,x)$，导数公式给出
$$
 P'(x)=3\mathbb E(1+K)=3+6x,\qquad P''(x)=3\cdot2=6.
$$
端点 $P(0)=0$，故 $P(x)=3x+3x^2$。在整个区间上斜率正且严格递增，因此曲线严格上升、严格凸；$P(1)=6$ 也与最后一个读数相符。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** 在 (23.3) 中取 $r=1$，这时 $c_{n,1}=1$；令 $U$ 在 $[0,1]$ 上均匀，$K\sim\mathrm{Bin}(n-1,x)$。因此误差至多 $L\mathbb E |(K+U)/n-x|$。拆出 $K-(n-1)x$ 和 $U-x$ 两项，用 Cauchy–Schwarz 及 $|U-x|\le1$，得到
$$
 \mathbb E |(K+U)/n-x|
 \le\frac{\sqrt{(n-1)x(1-x)}}{n}+\frac1n
 \le \frac{\sqrt{n-1}}{2n}+\frac1n.
$$
在左端，(23.1) 只有 $p_{n-1,0}(0)=1$ 的一项，故 $(B_nf)'(0)=n(f(1/n)-f(0))$；$n=1$ 也成立。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 二等分读数为 $1/2,0,1/2$，所以 $B_2f=\tfrac12((1-x)^2+x^2)=1/2-x(1-x)$。三等分读数为 $1/2,1/6,1/6,1/2$。两个端点权之和是 $1-3x(1-x)$，两个内部权之和是 $3x(1-x)$，得到
$$
 B_3 f=\tfrac12(1-3x(1-x))+\tfrac16(3x(1-x))
       =1/2-x(1-x).
$$
函数虽有折角、也凸，但在折角两侧分别是直线，不是严格凸函数。定理只在严格凸的前提下保证第二个不等式严格。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 固定 $n$，取 $f(t)=\sin(2\pi n t)$，采样点 $k/n$ 上有 $f(k/n)=0$，故 $B_n f=0$，但区间内同时有上升和下降。反过来，若同一个连续 $f$ 的每个 $B_nf$ 均不减，固定任意 $x<y$，先写 $B_nf(x)\le B_nf(y)$，再用第一章的一致收敛取极限，得到 $f(x)\le f(y)$，此时 $f$ 的确不减。这里只需要逐点极限，第一章给出了更强的一致极限。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 记读数的误差为 $\delta_k$。那么 $|\Delta^2\delta_k|=|\delta_{k+2}-2\delta_{k+1}+\delta_k|\le4\eta$。由 (23.1) 及权重和为一，二阶导数误差逐点至多 $4n(n-1)\eta$。取 $\delta_0=\eta,\delta_1=-\eta,\delta_2=\eta$，其余误差任选满足限制；在 $x=0$ 只有首项参与，误差正好等于 $4n(n-1)\eta$。因此不额外限制噪声的空间变化，就无法统一减小这个常数。

</div>

## 第二十四章　Bernstein 偏差、饱和与外推

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 凸性及 $\mathbb E(K/n)=x$ 给出左边。Taylor 公式与 $\|f''\|_\infty$ 有界给出
$$
 f(x+Y)-f(x)\le f'(x)Y+\tfrac12\|f''\|_\infty Y^2.
$$
取期望后线性项消失，二次项为所求。取 $f(t)=t^2$，其二阶导数恒等于二，且 Taylor 二阶式恰好等于原式，所以其实每个 $x$ 都达到上界；在 $x=1/2$ 处达到 $1/(4n)$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 写 $h(t)=g(t)-t(1-t)$。左半区间 $h(t)=t^2$，右半区间 $h(t)=(1-t)^2$；共同最大点为 $x_*=1/2$，最大值 $1/4>0$。在该点 $B_nh-h\le0$，而 $B_n(t(1-t))-x_*(1-x_*)=-1/(4n)$。二者相加，得 $B_ng(x_*)-g(x_*)\le-1/(4n)$，所以一致误差至少 $1/(4n)$。这里不需要对尖点处的 $g$ 求导，也不声称这就是它实际收敛阶。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 因 $f''(x)=12x^2$，(24.2) 的一致极限是 $A_1(x)=6x^3(1-x)$。连续函数的一致范数之差不超过原函数之差的范数，因此极限为 $\|A_1\|_\infty$。$A_1'(x)=6x^2(3-4x)$，于是最大点是 $x=3/4$，极限为 $6(3/4)^3(1/4)=81/128$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 展开 $(x+Y)^3$，用 (24.1) 得 $B_n f=x^3+3xp/n+p(1-2x)/n^2$，其中 $p=x(1-x)$。代入 $\mathcal E_n=2B_{2n}-B_n$ 后，$1/n$ 项完全抵消，剩下
$$
 (\mathcal E_n f)(x)-x^3=-\frac{x(1-x)(1-2x)}{2n^2}.
$$
中点和端点误差为零，左半内部为负、右半内部为正；关于中点反射后，保持 $x(1-x)$ 不变，只翻转 $1-2x$ 的符号。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 取固定 $x=1-4^{-1/n}$，于是 $(1-x)^n=1/4$。$f_m(0)=1$，而任何粗网格或细网格的正节点处都满足 $f_m(t)\to0$，因为 $0\le1-t<1$。这里的求和项数固定，故
$$
 \lim_{m\to\infty}(\mathcal E_n f_m)(x)
    =2(1-x)^{2n}-(1-x)^n=-1/8.
$$
因此充分大的整数 $m$ 即可保证负值。同时 $f_m'(t)=-m(1-t)^{m-1}\le0$、$f_m''(t)=m(m-1)(1-t)^{m-2}\ge0$，且 $f_m(t)\ge0$；例子满足全部要求。该极限保持 $n,x$ 不动，与固定 $f$ 后令 $n$ 增大的逼近定理不是同一顺序。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1。** 式 (25.2) 逐次给 $P_2=(3x^2-1)/2$、$P_3=(5x^3-3x)/2$。利用 $\int_{-1}^1x^{2m}\,dx=2/(2m+1)$，
$$
\|P_2\|^2=\tfrac14(18/5-4+2)=2/5,\qquad
\|P_3\|^2=\tfrac14(50/7-12+6)=2/7 .
$$
而 $\langle P_3,P_1\rangle=(5\cdot2/5-3\cdot2/3)/2=0$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2。** 再用递推得到 $P_4=(35x^4-30x^2+3)/8$，所以 $x^4=(8/35)P_4+(4/7)P_2+1/5$。正交投影删去 $P_4$，所求二次多项式为 $(4/7)P_2+1/5=6x^2/7-3/35$。平方误差为 $(8/35)^2\|P_4\|_2^2=(8/35)^2(2/9)=128/11025$。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3。** 因为 $P_1(0)=0,P_2(0)=-1/2$，$K_2(x,0)=\tfrac12-\tfrac54P_2(x)=\tfrac98-\tfrac{15}{8}x^2$。对角值为 $9/8$；(25.4) 所在定理的取等多项式为 $p(x)=1-(5/3)x^2$，最小平方范数 $8/9$。也可直接展开其平方积分，得 $2-20/9+10/9=8/9$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4。** $K_2(x,1)=\tfrac12+\tfrac32x+\tfrac52P_2(x)$，在 $x=1$ 为 $9/2$。归一化后最优者为 $(5x^2+2x-1)/6$，平方范数 $2/9$。比较者 $((1+x)/2)^2$ 也在 $1$ 处取一，但平方范数是 $2\int_0^1z^4\,dz=2/5$，较大；再生核给出的是整体平方范数而非逐点非负性的最优。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5。** 对 $m,n\ge1$，分部积分与 (25.3) 给
$$
\int_{-1}^1(1-x^2)P_n'P_m'
=n(n+1)\int_{-1}^1 P_nP_m
=\frac{2n(n+1)}{2n+1}\delta_{nm}.
$$
这里边界项由 $1-x^2$ 消去。$P_1'=1$ 给次数零，范数平方 $4/3$；一般 $P_n'$ 次数为 $n-1$，所以导数族从常数连续地覆盖所有多项式次数，不须把 $P_0'=0$ 算成一个基元。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1。** 只有端点，因 $P_1(\pm1)^2=1$，两个权重均为一，所以 $\mathcal Q_1(f)=f(-1)+f(1)$。它对常数和一次项都精确；对 $x^2$ 给二，而积分为 $2/3$，故误差 $I-\mathcal Q_1=-4/3$，与二阶导数正时规则高估一致。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2。** $P_2'=3x$ 给唯一内节点 $0$，$P_2(0)^2=1/4$，所以权重是 $1/3,4/3,1/3$，即 $[f(-1)+4f(0)+f(1)]/3$。对 $x^4$，$I-\mathcal Q_2=2/5-2/3=-4/15$。在 (26.2) 中 $L_2=3/2$，四阶导数的范数为 $24$，故上界为 $6/(2\cdot5\cdot(3/2)^2)=4/15$，正好取等。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3。** $P_3'=(15x^2-3)/2$，所以内节点为 $\pm1/\sqrt5$。在这些点 $P_3(x)=-x$，由权重公式得内权重各 $5/6$，两个端权重各 $1/6$。对 $x^4$，求积值 $1/3+(5/3)(1/25)=2/5$，等于积分。对 $x^6$，求积值为 $1/3+(5/3)(1/125)=26/75$，积分为 $2/7$，所以误差 $I-\mathcal Q_3=-32/525$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4。** 用前一节的首一节点多项式 $W=(x^2-1)\prod_{i=1}^{n-1}(x-x_i)^2$。因为 $W$ 首一且次数 $2n$，$x^{2n}-W$ 的次数至多 $2n-1$，故求积与积分的差只来自 $W$。$\mathcal Q_n(W)=0$，而 $W=-(1-x^2)(P_n')^2/(nL_n)^2$，所以 $\mathcal Q_n(x^{2n})-I(x^{2n})=-I(W)$，正是所求积分。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5。** 令 $s=(b-a)/2$、$m=(a+b)/2$，换元 $x=m+s\xi$。新节点为 $m+s x_i$，权重为 $s w_i$。积分和求积的差等于 $s$ 乘函数 $g(\xi)=f(m+s\xi)$ 在参考区间上的差，而 $g^{(2n)}(\xi)=s^{2n}f^{(2n)}(m+s\xi)$，故 (26.2) 常数乘 $s^{2n+1}=((b-a)/2)^{2n+1}$。新权重和是 $b-a$，符号结论保持。

</div>

## 第二十七章

[返回第二十七章习题](27_point_mass_uvarov_updates_and_reproducing_kernels.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** $K_0=1$、$P_1=x$、$h_1=1/3$；在 $c=1,\tau=1$ 代 (27.4) 得
$$
             P_1^\tau=x-1/2,\qquad h_1^\tau=1/3+1/2=5/6 .
$$
在原概率测度下，$\int(x-1/2)d\mu=-1/2$；新增点处取值为 $1/2$，故新积分为零。直接算平方，原测度给 $1/3+1/4$，点质量再给 $1/4$，也为 $5/6$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** $K_1(x,y)=1+3xy$，$K_1(1,1)=4$，更新的比例系数是 $(1/2)/(1+(1/2)4)=1/6$。故 $K_1^\tau(1,1)=4-16/6=4/3$，$K_1^\tau(0,0)=1-1/6=5/6$。取值约束在 $1$ 的归一化核不变，仍是 $(1+3x)/4$；最小能量为 $3/4$，比旧能量 $1/4$ 恰多 $1/2$。在 $0$ 取一的最小能量则变成 $6/5$，增加量并不是点质量本身。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 若 $P_n(c)=0$，新增低次修正的系数和新增范数项在 (27.4) 都为零。也可直接说，对任一低次 $q$，新增内积项 $\tau P_n(c)q(c)$ 为零，新增平方项也为零。均匀概率测度的 $P_1=x$ 在 $0$ 就有根；但 $K_1(0,0)=1$，加质量后按 (27.2) 成为 $1/(1+\tau)$。因此“这一个正交多项式不变”不能推成“整个空间的核不变”。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 记 $K=K_{n-1}(\cdot,c)$，$k=K(c)>0$。由 (27.4) 得逐系数极限 $P_\infty=P_n-(P_n(c)/k)K$。它首一且 $P_\infty(c)=0$。另一个可行多项式必写成 $P_\infty+r$，其中 $r$ 次数不超过 $n-1$ 且 $r(c)=0$。由旧正交性及再生式，
$$
          \langle P_\infty,r\rangle_\mu
                   =-(P_n(c)/k)r(c)=0 .
$$
故旧平方范数增加 $\|r\|_\mu^2$，只有 $r=0$ 取等。这个极限可解释为硬条件：不是让高权重点“拟合得差不多”，而是精确强制该处取零。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 以 $(-1,1)$ 为点的顺序，$p=(2/3,2/3)^{\mathsf T}$；$G$ 对角为 $4$、非对角为 $-2$，$W=I$。于是
$$
  \begin{pmatrix}5&-2\\-2&5\end{pmatrix}d
     =\begin{pmatrix}2/3\\2/3\end{pmatrix},
  \qquad d=\begin{pmatrix}2/9\\2/9\end{pmatrix}.
$$
两个核列分别是 $1-3x,1+3x$，故总修正是 $4/9$，新首一多项式为 $x^2-7/9$。它在旧概率测度的积分是 $1/3-7/9=-4/9$，两点各贡献 $2/9$，相消。关于 $x$ 的正交也可由偶对称立即核对。

</div>

## 第二十八章

[返回第二十八章习题](28_christoffel_linear_weight_and_interlacing.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** $c=0$，所以 $r_1=(1/6)/(-1/2)=-1/3$。分子是 $P_2+(1/3)P_1=x^2-(2/3)x$，除以 $x$ 得 $Q_1=x-2/3$。原 $h_1=1/12$，新平方范数为 $-r_1h_1=1/36$。直接积分可得 $\int_0^1x(x-2/3)\,dx=1/3-1/3=0$，平方积分为 $1/4-4/9+2/9=1/36$。即使新测度不归一化，这也是按题设所用原权得到的范数。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** $c=1$，$r_1=P_2(1)/P_1(1)=1/3$。分子是 $x^2-(4/3)x+1/3=(x-1)(x-1/3)$，故 $Q_1=x-1/3$。新权是 $-(x-1)$，平方范数取 $+r_1h_1=1/36$，不是负值。原根为 $1/2$，新根为 $1/3$，确实向改权较大的左侧移动。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 在 $c=-1$，$r_2=(-2/5)/(2/3)=-3/5$。于是
$$
    Q_2=\frac{x^3+(3/5)x^2-(3/5)x-1/5}{x+1}
        =x^2-(2/5)x-1/5 .
$$
其在旧根 $\xi_1=-1/\sqrt3,\ \xi_2=1/\sqrt3$ 上分别为 $2/15+(2/5)/\sqrt3>0$、$2/15-(2/5)/\sqrt3<0$，后一个不等式因 $1/\sqrt3>1/3$。又 $Q_2(1)=2/5>0$。两次变号说明两新根分别在 $(\xi_1,\xi_2)$ 与 $(\xi_2,1)$；二次多项式没有余下根，不用计算近似值。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** $P_0=1,h_0=1$、$P_1=x-1/2,h_1=1/12$，故 $K_1(0,0)=1+12(1/2)^2=4$。左端点权 $1/4$，从常数精确得另一个权 $3/4$；内点是 $2/3$。求积对 $x,x^2$ 分别给 $(3/4)(2/3)=1/2$、$(3/4)(4/9)=1/3$，与积分相同；对 $x^3$ 给 $(3/4)(8/27)=2/9$，而积分为 $1/4$，不相同。因此在此例精确到二次，不能提高到三次。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 一次首一正交多项式的根是对应权下的加权平均。新测度总质量为 $\int(x-c)d\mu=m-c>0$，新的一阶矩为 $\int x(x-c)d\mu=\sigma^2+m^2-cm$。取比即为 $m+\sigma^2/(m-c)$。由于方差严格正，新根始终在旧根 $m$ 的右边；当 $c\to-\infty$，增量趋零。整体乘常数不改变首一正交多项式，相对来看 $x-c$ 除以 $-c$ 正趋于常数一。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** 原始有号权是 $(1/2,-1,1/2)$，故 $w=(1/4,1/2,1/4)$，$L(f)=(f(-1)-2f(0)+f(1))/4$。当 $f(x)=x^2$ 时 $L(f)=1/2$，而任意一次以下多项式都被 $L$ 消去，所以误差下界为 $1/2$。常数多项式 $p_*=1/2$ 令 $f-p_*$ 的值总在 $[-1/2,1/2]$ 中并达到两端，取到下界。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 在相应的三个带号点有 $M(d)=\max(a,|b|-a)$，而 $\|d\|_\infty=|a|+|b|$。若 $a<0$，$M(d)=|a|+|b|$。若 $a\ge0$，当 $a\ge |b|/2$ 时 $a\ge(a+|b|)/3$；当 $a\le |b|/2$ 时，$|b|-a\ge(a+|b|)/3$。所以 $\gamma=1/3$ 是一个可用的强唯一常数。对 $d=t(1/2+x)$，小正 $t$ 时残量在 $x=t/2$ 的值为 $-1/2-t/2-t^2/4$，两个端点的绝对值都不超过它的模。于是
$$
 \frac{\|f-p_*-d\|_\infty-1/2}{\|d\|_\infty}
                =\frac{t/2+t^2/4}{3t/2}=\frac13+\frac{t}{6}.
$$
趋零时比值趋 $1/3$，不能有更大的统一常数。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** 三个带号残量为 $0.51,0.51,0.47$，故 $m=0.47$。残量 $x^2-0.02x-0.51$ 的顶点在 $x=0.01$，取值 $-0.5101$，两端值的模不超过 $0.5101$，故可取 $U=0.5101$。在端点插值时 $\Lambda_J=1$，两端的权重均为 $1/4$，所以 $C_J=3$，得到 $\|p-p_*\|\le 3(0.5101-0.47)=0.1203$。这是不先知道最优解的可核实上界；已知 $p_*=1/2$ 时，真实距离是 $\|0.01+0.02x\|_\infty=0.03$。此外有限读数直接给更好的最小误差下界 $L(f)=0.5$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 记 $W(x)=(x^2-1)U_n(x)$，其根多项式和首一根多项式只差一个非零常数，所以 $|\gamma_i|$ 正比于 $1/|W'(x_i)|$。对内部点 $\theta_i=i\pi/(n+1)$，$|\frac{d}{dx}U_n(\cos\theta_i)|=(n+1)/\sin^2\theta_i$，故 $|W'(x_i)|=n+1$。端点 $U_n(1)=n+1$、$U_n(-1)=(-1)^n(n+1)$，所以 $|W'(\pm1)|=2(n+1)$。原始端点权重为内部的一半；归一化后内部权重是 $1/(n+1)$，两端均是 $1/(2(n+1))$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 将任一候选 $p$ 平移为 $p+q$ 是 $\mathcal P_n$ 到自身的双射，而且 $(f+q)-(p+q)=f-p$。故最小误差相同，唯一最优解恰作同样平移。若 $q\ne0$，目标变化范数与最优解变化范数同为 $\|q\|_\infty$，任何适用于所有这类情况的 Lipschitz 常数至少为一。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 任选 $n+1$ 个不同点，令 $p_0$ 为它们上对 $f$ 的插值。若找不到同时不在原节点集且满足 $f(t)\ne p_0(t)$ 的点，$f$ 就等于 $p_0$，与题设矛盾。将这个点插进来，再重新按顺序指定交错符号。交错泛函对 $p_0$ 为零，而 $f-p_0$ 只在新点给非零读数，所以得到非零的 $\delta$。若符号相反则整串翻转，得到 $\delta_0>0$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 初始条件 $1-p(-1)=\delta$、$p(0)=\delta$、$1/4-p(1/2)=\delta$，给 $p=1/4-x/2$、$\delta=1/4$。残量 $x^2+x/2-1/4$ 在 $x=-1/4$ 有最小值 $-5/16$，在右端有值 $5/4$，故 $U=5/4$ 于 $t=1$ 取到。它同最近的 $1/2$ 上的残量同号，换掉 $1/2$。新的参考点 $-1,0,1$ 给新点 $t=1$ 权重 $1/4$，故
$$
 \delta'=1/4+(1/4)(5/4-1/4)=1/2.
$$
新插值多项式是常数 $1/2$，全区间最大残量恰为 $1/2$，故停止。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 在 $x_0<t<x_1$ 插入负峰要删去同为负的相邻点 $x_1$，新序列 $(x_0,t,x_2)$ 的符号仍为 $+,-,+$。在 $x_2<t$ 插入负峰，最近的 $x_2$ 是正峰，可保留，四点符号为 $+,-,+,-$。删去另一端 $x_0$，新序列 $(x_1,x_2,t)$ 的符号为 $-,+,-$。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 任取区间点 $x$，在网格中可选 $y$ 距它至多 $h$，因此 $|(f-p)(x)|\le |(f-p)(y)|+(L_f+M)h$。于是
$$
                    U_{\mathrm{up}}=U_{\mathrm{grid}}+(L_f+M)h
$$
是上界；参考下界是 $\delta$，所以 $E\in[\delta,U_{\mathrm{up}}]$。若 $U_{\mathrm{up}}-\delta$ 低于所设误差容差便可停止；若还要求多项式本身的距离，就用上一章 (29.5) 的 $C_J(U_{\mathrm{up}}-\delta)$ 与所设距离容差比较，不把网格最大值直接当作上界。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 若未已经最优，满足条件的新峰仍严格高于参考幅度，原交换闭合且下界逐次增大。故统一导数界、参考间距和最小权重 $c$ 的证明不变。用实际新峰幅度代替 (30.2) 的 $U_k$，得 $\delta_{k+1}-\delta_k\ge c\theta(U_k-\delta_k)$。因为 $U_k\ge E\ge\delta_{k+1}$，
$$
 E-\delta_{k+1}\le (1-c\theta)(E-\delta_k),\qquad
               U_k-\delta_k\le (E-\delta_k)/(c\theta).
$$
所以参考下界仍以固定几何因子收敛，误差上界也跟上；强唯一性再次把两者收敛传给候选多项式。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 三个奇异值为 $5,3,1$，之后补零，故 (31.2) 给 $(d_0,d_1,d_2,d_3)=(5,3,1,0)$。对任一候选直线 $V$，$P_VT$ 在前两个坐标张成的平面上至多秩一，必有单位向量 $x$ 被它送到零。在该平面内 $\|Tx\|\ge3$，所以这一个椭球点到 $V$ 的距离就至少为 $3$。保留第一坐标轴则刚好达到这一界。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** $s=2$ 时，系数伸缩为 $(1+k^2)^{-1}$。宽度依次取第 $n+1$ 大伸缩，给
$$
 d_2=\frac12,\qquad d_3=d_4=\frac15,\qquad d_5=\frac1{10}.
$$
重复来自每个正频率有正弦、余弦两个模式：只加入其中一个时，另一个还保留相同的最坏长度，所以宽度在这两步间不下降。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** (31.4) 给 $d_{M-1}=1/\sqrt M$。取单位法向量 $u=(1,\ldots,1)/\sqrt M$，令超平面 $V=\{x:\sum_i x_i=0\}=u^\perp$。每个正、负顶点到它的距离为 $|\langle\pm e_i,u\rangle|=1/\sqrt M$，故整个凸包的距离至多此值；任一顶点达等。这个最优超平面没有省去一个孤立坐标，而是沿法向把每个坐标分摊同样的一份误差。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 在 $1<t<2$ 时，(31.4) 的第三项已为零，前两项给
$$
 (1-t^2/9)+(1-t^2/4)=1,
 \qquad t^2=36/13 .
$$
所得 $t=6/\sqrt{13}$ 确在 $(1,2)$ 内。左侧阈值函数随 $t$ 严格下降直到消失，故这个等号值是最小可行值。取单位向量 $u=(3,2,0)/\sqrt{13}$，直线为 $\mathbb Ru$。三点到它的距离平方分别为
$$
 9(1-9/13)=36/13,\quad
 4(1-4/13)=36/13,\quad 1 .
$$
因此前两个顶点同时成为最坏点，第三个不达阈值，空间正好达到最优宽度。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 任给 $\eta>0$，取维数分别至多 $n,m$ 的空间 $V,W$，使 $\mathcal K,\mathcal L$ 到它们的最大距离不超过 $d_n(\mathcal K)+\eta$、$d_m(\mathcal L)+\eta$。对任意 $f+g$，$P_Vf+P_Wg$ 属于 $V+W$，所以
$$
 \operatorname{dist}(f+g,V+W)
 \le\|f-P_Vf\|+\|g-P_Wg\|
 \le d_n(\mathcal K)+d_m(\mathcal L)+2\eta .
$$
由于 $\dim(V+W)\le n+m$，按宽度取下确界并让 $\eta\downarrow0$ 即得所需。这里不要求两个空间互相垂直。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** 以定理 31.1 的左奇异向量 $v_j$ 为坐标，依次选 $f_j=s_{j+1}v_{j+1}$（从 $j=0$ 编号），它属于椭球，因为它是右奇异单位向量 $u_{j+1}$ 的像。选过前 $n$ 个方向后，椭球距它们的最大距离是 $s_{n+1}$：奇异展开给上界，而下一个所选的点达到上界。因此每次选择都是真正的最大残差点，贪心误差序列等于宽度序列。若秩为 $r<\infty$，前 $r$ 步送入全部非零奇异方向，此后误差为零。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** 开始时所有单位坐标顶点的距离都是一，任取一个合法。若已经选择前 $n$ 根坐标轴，所有未选坐标顶点仍距该空间一，而整个凸包由顶点距离的凸性至多为一。因此继续选未选坐标轴是合法的精确贪心选择，且 $\sigma_n=1$ 对 $0\le n<M$ 都成立。第三十一章给 $d_{M-1}=1/\sqrt M$。所以这一条合法贪心序列的误差在最后一维之前仍为最优值的 $\sqrt M$ 倍，不能推出逐步最优性。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 取 $K=4,m=1$ 后，估计为
$$
 \sigma_N^2\sigma_{N+1}^2\sigma_{N+2}^2\sigma_{N+3}^2
 \le\frac{256}{27}\,\gamma^{-8}\sigma_N^2d_1^6 .
$$
每个左侧因子至少为 $\sigma_{N+4}^2$，故
$$
 \sigma_{N+4}\le (256/27)^{1/8}\gamma^{-1}\sigma_N^{1/4}d_1^{3/4}.
$$
这次头尾列数不相等，因此最优一维宽度出现的权重是四分之三，而不是两倍尺度界中的二分之一。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 在 (32.2) 中取 $N=0$，得到
$$
 \sigma_{2n}\le\frac{\sqrt{2C\sigma_0}}{\gamma}
             \exp\bigl(-(c/2)n^\beta\bigr).
$$
对任一整数 $j\ge2$，令 $n=\lfloor j/2\rfloor$；有 $2n\le j$ 且 $n\ge j/3$。单调性给
$$
 \sigma_j\le\frac{\sqrt{2C\sigma_0}}{\gamma}
             \exp\bigl(-c'j^\beta\bigr),\qquad c'=\frac{c}{2\cdot3^\beta}.
$$
再取 $C'\ge\max(\sqrt{2C\sigma_0}/\gamma,\sigma_0 e^{c'})$，即可同时覆盖 $j=0,1$。贪心序列保留指数幂 $\beta$，但系数 $c'$ 变小。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** 每次只要还有误差，弱贪心条件 $\gamma>0$ 就迫使选出的向量不在已有空间中，所以新添一个独立方向。全部选择来自 $\mathcal K$，故 $V_n$ 始终包含于其 $r$ 维线性张成空间，做满 $r$ 步时必须等于它，误差为零。反过来若在 $n<r$ 时就出现零误差，由 (31.1) 中的正交距离性质，所有 $\mathcal K$ 的点都已在 $V_n$ 中，其张成空间也只能有至多 $n$ 维，矛盾。因此首次零误差恰发生在第 $r$ 步；$r=0$ 时初始即零。

</div>

## 第三十三章

[返回本章](33_defect_sensitive_rational_minimax_and_alternation.md)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** $P=x+1,Q=x+3$ 互素且分母在区间上为正。两者次数均为一，所以
$$
 \delta=\min(3-1,2-1)=1,\qquad D=3+2-1=4.
$$
需 $D+2=6$ 个交错点。对指定多项式，选
$$
 U=x^3-3x^2+9x+\frac{27}2,\qquad V=\frac{81}2 .
$$
直接展开 $(x+3)U=x^4+\frac{81}2(x+1)$，从而
$$
 QU-PV=x^4 .
$$
$U$ 的次数三、$V$ 的次数零均符合名义类型允许的扰动次数，且正分母对于充分小的 $\epsilon$ 保持为正。这个例子具体展示了有效次数为四时，虽然分母扰动不必取足二次，但仍能实现任意四次的交叉分子。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** 取 $r=1/2$，其既约分子、分母均为常数，因此 $\delta=1,D=1$。在 $x=-1,0,1$ 三个点上，误差分别为 $1/2,-1/2,1/2$。又 $|x|\in[0,1]$，全区间误差确为 $1/2$。定理 33.3 给最优性，推论 33.4 给在整个有理函数集合内的唯一性。

对任意正的常数 $c$，由于 $|x|$ 的值域就是 $[0,1]$，凸函数 $y\mapsto|y-c|$ 的最大值取于端点，因此
$$
 E(c)=\max(c,|1-c|)
 =\frac12+\left|c-\frac12\right|
 \qquad(c>0).
$$
它只在 $c=1/2$ 时达到最小值。以上并未将原有理问题缩减为只允许常数；其全体竞争者的排除来自缺陷交错定理。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 既约分子、分母均为一次，名义类型为 $(2,2)$，故 $\delta=1,D=3$，需五个递增交错点。由 $T_4(\cos\theta)=\cos(4\theta)$，在区间上 $|T_4|\le1$，且
$$
 (x_0,x_1,x_2,x_3,x_4)=
 \left(-1,-\frac1{\sqrt2},0,\frac1{\sqrt2},1\right)
$$
的函数值依次为 $1,-1,1,-1,1$。候选 $r$ 的误差是 $T_4/10$，故这些点正好实现绝对值 $1/10$ 的交错。因此 $r$ 为唯一最佳逼近，最优误差为 $1/10$。它的实际次数并未用满指定类型，不妨碍最佳性。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 对零函数采用 $P=0,Q=1$ 的约定。其缺陷为 $n=5$，所以有效次数 $D=1+5-5=1$。误差 $2x^2-1$ 在全区间的绝对值最大为一，且在 $-1,0,1$ 处分别为 $1,-1,1$。三点满足所需交错，故零函数为唯一最佳逼近、误差为一。

另一个直接的解释是：任意严格更好的 $A/B$（其中 $B>0$）在这三个节点必须依次严格为正、负、正；其分子次数至多一，不可能在不同的两个开区间各有一个零点。即便允许分母使用五次，分母保持正值不增加这里的符号变化次数。因此名义次数和推出来的八个节点并非必要，零函数的实际有效自由度只有一个多项式次数。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 试取 $r=1/2$，则带权误差为
$$
 e(x)=(1+x)(f(x)-1/2)=8x^2-8x+1=T_2(2x-1).
$$
在 $[0,1]$ 上 $|e|\le1$，三个递增节点 $0,1/2,1$ 上的误差依次为 $1,-1,1$。由于常函数在类型 $(1,1)$ 中的缺陷为一、有效次数为一，恰需三个交错点；且权 $1+x$ 在全区间严格正。故定理 33.3 证明 $r=1/2$ 最佳，推论 33.4 证明其唯一性，带权最优误差恰为一。若按未乘权的图像寻找相同高度的峰值，三个误差的绝对值通常不同，但这并不否定上述带权结论。

</div>

## 第三十四章

[返回本章](34_positive_denominator_certificates_and_rational_grid_minimax.md)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** 配方得到
$$
 Q(t)=(t-1/2)^2+1/20 .
$$
故最小值为 $1/20>0$。在二次 Bernstein 基下，
$$
 (b_0,b_1,b_2)=(3/10,-1/5,3/10),
$$
可见固定次数上的系数可能为负。升阶到十次时，命题 34.1 给
$$
 b_j^{(10)}=\frac3{10}-\frac j{10}+\frac{j(j-1)}{90}
           =\frac{j^2-10j+27}{90}
           =\frac{(j-5)^2+2}{90}.
$$
其最小值在 $j=5$ 达到 $1/45>0$，所以十次表示给出正分母证书。统一误差常数只有二次项贡献，
$$
 C_Q=\frac12\cdot1\cdot2\cdot1=1 .
$$
这个普适常数的误差界相对实际系数可能偏松，但当次数足够大时仍能保证正性。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 候选为非零常函数，故在类型 $(1,1)$ 中缺陷一，有效次数一。三个节点误差依次为 $11/20,-9/20,11/20$，由推论 33.5，
$$
 E_*\ge9/20 .
$$
又 $|x|\in[0,1]$，所以候选误差最大是 $\max(9/20,11/20)=11/20$，提供连续上界。无需知道任何参数盒是否包含最优函数即可得到
$$
 \frac9{20}\le E_*\le\frac{11}{20}.
$$
若网格为 $\{-1,0,1\}$，相邻节点间距皆为一，距离最近节点最远的位置是两个中点 $\pm1/2$，所以 $h_G=1/2$。通用的连续模上界若单独使用可能比已经精确算出的实际误差更松，应优先使用经过验证的较紧上界。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** $P=c$ 是零次 Bernstein 系数；$Q=1+bx$ 的一次系数为 $1,1+b$，因此参数条件等价于
$$
 -2\le c\le2,\qquad -1/2\le b\le1.
$$
在两个节点 $x=0,1$ 上，固定误差阈值给
$$
 -\epsilon\le1-c\le\epsilon,\qquad
 -\epsilon(1+b)\le\frac{1+b}{2}-c\le\epsilon(1+b).
$$
这里 $\epsilon$ 一经固定，都是关于 $c,b$ 的线性约束。若 $\epsilon=0$，第一式给 $c=1$，第二式给 $1+b=2$ 即 $b=1$。它符合参数界，且 $1/(1+x)$ 就是原目标函数，所以此网格候选同时在整个区间精确。最小误差为零。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** 分子导数约束和分母导数约束分别给
$$
 \|P'\|_\infty\le\frac{2mA}{L}=6,\qquad
 \|Q'\|_\infty\le\frac{N(B-\eta)}L=3 .
$$
分母全区间至少为 $1/2$，所以商导数的上界是
$$
 K_{\mathcal K}\le6/(1/2)+3\cdot3/(1/2)^2
 =12+36=48.
$$
目标函数的 Lipschitz 常数为二，故定理 34.4 给
$$
 \|f-P/Q\|_\infty
 \le\frac1{10}+\frac{2+48}{1000}
 =\frac3{20}.
$$
其中最显著的放大来自分母下界的平方出现在商导数的第二项；如果分母变得很接近零，即使网格误差仍小，也不能沿用现在的连续误差预算。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 此时 $b\le1/2$，所以归一化分母在一处的值 $q=1+b$ 至多为 $3/2$。若误差阈值为 $\epsilon$ 且可行，零点误差给 $c\ge1-\epsilon$，另一节点误差给 $c/q\le1/2+\epsilon$，故
$$
 1-\epsilon\le c\le q(1/2+\epsilon)
 \le\frac32(1/2+\epsilon)=\frac34+\frac32\epsilon.
$$
整理得 $\epsilon\ge1/10$。取 $c=9/10,b=1/2$，满足所有界，两个节点误差正好是 $1/10,-1/10$，故受限制网格最小值为 $1/10$。

但原始类型 $(0,1)$ 的连续问题允许 $c=b=1$，此时 $P/Q=f$，误差为零。因此受限制网格最小值 $1/10$ 大于原问题最优误差零。错误的原因并不是网格太粗，而是额外的分母参数盒排除了原问题的真正最优函数；在不知道盒是否包含最优解时，必须用独立的交错或其他证书给原问题做下界。

</div>

## 第三十五章

[返回本章](35_fekete_points_and_chebyshev_constants.md)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 两点最大距离为二，故 $d_2=2$。对三点写 $x\le y\le z$，令 $L=z-x\le2$，则
$$
 (y-x)(z-y)(z-x)\le\frac{L^3}{4}\le2.
$$
等号可由 $x=-1,y=0,z=1$ 取得，所以 $V_3=2$，$d_3=2^{1/3}$。两者都大于超限直径 $d([-1,1])=1/2$。超限直径是归一化点组极值的渐近量，不能只用两三个点的直径直接代替。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 对某个 Fekete 点 $z_i$，固定其他 $n$ 个点，将它移动到任意 $z\in E$。新 Vandermonde 乘积不超过原最大值；约去其余点对距离的正乘积后得到
$$
 \left|\prod_{j\ne i}(z-z_j)\right|
 \le\left|\prod_{j\ne i}(z_i-z_j)\right|.
$$
正好给出 Lagrange 基多项式 $\ell_i(z)=\prod_{j\ne i}(z-z_j)/(z_i-z_j)$ 满足 $|\ell_i(z)|\le1$，而且在自身节点等于一。因而这些基函数的一致范数恰为一；各基模之和仍可能随点数增长。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** 半径为三的闭圆盘有首一最优范数 $t_n=3^n$（Cauchy 系数估计与 $z^n$ 的达到性）。单位圆盘的有限点量为 $d_n=n^{1/(n-1)}$，按距离缩放有
$$
 d_4=3\cdot4^{1/3},\qquad d(E)=\lim_{n\to\infty}d_n=3.
$$
有限的根范数 $t_3^{1/3}=3$ 与 $d_4$ 并不相等，虽然两种归一化量的渐近极限相同。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** 两点最大距离为二，所以 $d_2=2$。三点只能选全部集合才能得到非零最大值，点对距离积为 $1\cdot2\cdot1=2$，所以 $d_3=2^{1/3}$。选四个点必重复，故 $d_4=0$，以后都为零。因此 $d(E)=0=t(E)$。首一多项式 $P(z)=z(z-1)(z-2)$ 在集合上恒为零，次数为三，故 $t_3=0$。更低次数的非零首一多项式不能有三个不同零点，这确实是最小次数。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** $x=4+2u$ 将 $[-1,1]$ 映到 $[2,6]$，故首一最优范数按 $2^n$ 缩放：
$$
 t_n([2,6])=2^n\cdot2^{1-n}=2\quad(n\ge1).
$$
达到它的首一多项式可取 $P_n(x)=2T_n((x-4)/2)$，因 $T_n$ 最高次系数为 $2^{n-1}$，代入后乘二使最高次系数为一。其一致范数为二。由此 $d=t=\lim_n2^{1/n}=1$，也可直接使用区间长度除以四得到。

</div>

## 第三十六章

[返回本章](36_logarithmic_capacity_and_discrete_energy_limits.md)

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 设 $E$ 可数，写为有限或可数点的并。对于任意支撑于 $E$ 的概率测度 $\mu$，由可数可加性 $\sum_{z\in E}\mu(\{z\})=1$，所以至少有一个点 $a$ 的质量为正。在乘积测度中单点 $(a,a)$ 的质量为 $\mu(\{a\})^2>0$，而对数核在此为负无穷。核的正部有界，因此 $I(\mu)=-\infty$。所有概率测度的能量均如此，故 $\operatorname{cap}(E)=0$。即使无限紧集的每个固定有限点极值 $d_n$ 都正，也可能在 $n\to\infty$ 时趋零；正的有限极值不保证正容量。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 令 $T(z)=a+bz$，$\widetilde\mu=T_\#\mu$。由 $|T(z)-T(w)|=|b||z-w|$，
$$
 I(\widetilde\mu)=\iint\log|T(z)-T(w)|\,d\mu(z)d\mu(w)
 =\log|b|+I(\mu).
$$
此式也适用于能量为负无穷的测度。由于 $T$ 可逆，原集合和像集合上的概率测度一一对应，取上确界并指数化得 $\operatorname{cap}(a+bE)=|b|\operatorname{cap}(E)$。若 $\mu$ 达到原最大能量，则其推前 $\widetilde\mu$ 达到新最大能量，故平衡测度按同一变换推前。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 单位圆周均匀角度测度的对数能量为零。将它缩放二倍，能量增加 $\log2$，故所给圆周均匀测度具有能量 $\log2$。上一章已算超限直径为二，因此该测度达到容量上界，$\operatorname{cap}(E)=2$。闭圆盘的超限直径也等于二，所以其容量相同，且仍可以用支撑在外圆周上的这份均匀测度达到最大能量。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 将 $[-1,1]$ 上的平衡测度通过 $x=4+2u$ 推前。利用 $du=dx/2$，
$$
 d\nu(x)=\frac{dx}{\pi\sqrt{(x-2)(6-x)}},\qquad 2<x<6.
$$
原能量为 $-\log2$，缩放二倍使其增加 $\log2$，故新能量为零。此测度由缩放公式仍为平衡测度，所以区间容量为 $e^0=1$。直接用长度除以四也得到一。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 记归一对数距离平均为 $E_n$，经验测度为 $\nu_n=n^{-1}\sum_i\delta_{w_i^{(n)}}$。对固定截断参数 $M>0$，
$$
 I_M(\nu_n)\ge\frac{n-1}nE_n-\frac Mn.
$$
这与 Fekete 点证明中的估计完全相同，只是归一平均不再恰等于 $\log d_n$。若沿子列 $\nu_n$ 弱收敛到 $\nu$，由截断能量弱连续性及假设得 $I_M(\nu)\ge\log d(E)$。令 $M\to\infty$，得 $I(\nu)\ge\log d(E)$。任意概率测度能量不超过 $\log d(E)$，因此它达到最大值，为平衡测度。固定 $n$ 的经验测度却仍为原子测度，乘积测度在对角线至少有 $1/n$ 的质量，未截断核在那里为负无穷，所以 $I(\nu_n)=-\infty$。这正是必须先固定截断、取弱极限，再撤掉截断的原因。

</div>

## 第三十七章

[返回本章](37_korovkin_positive_operators_and_moment_tests.md)

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1** $D_L\le1/100$，取 $\delta=1/10$，模连续性 $\omega(f,\delta)\le5\delta=1/2$。公式 (37.1) 给 $\|Lf-f\|_\infty\le(1/2)(1+1)=1$。利用 Lipschitz 性本身还可直接写
$$
 |Lf(x)-f(x)|\le5\int |t-x|\,d\mu_x(t)
 \le5\sqrt{D_L(x)}\le\frac12.
$$
因此直接界更好，原因是它无需用一般模连续性的分段上界来处理全尺度差值。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2** 中心矩非负，且由其展开式及 $0\le x\le1$，
$$
 0\le D_{L_n}(x)
 \le\frac3n+2\cdot\frac2n+\frac1{n^2}
 =\frac7n+\frac1{n^2}.
$$
三项测试误差均趋零，故由 Korovkin 定理，这列正算子对每个连续函数均一致趋向恒等。这个判断并不要求每个算子从一开始精确保持常数。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3** $L1=1,Le_1=x,Le_2=x$。故中心二次矩为
$$
 D_L(x)=x-2x^2+x^2=x(1-x).
$$
其上确界恒为 $1/4$，不会随序列编号下降。特别地，在二次函数上 $\|Le_2-e_2\|_\infty=\max x(1-x)=1/4$ 恰不趋零。所以即使它是正算子且常数、一次函数完全精确，也不能把固定的端点插值重复使用当作趋于全体函数的逼近序列。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4** 将周期函数视为单位圆周上的连续函数，坐标是 $(\cos t,\sin t)$。用于定理 37.3 的平方模函数就是 $\cos^2t+\sin^2t=1$，已包含在常数测试中。于是三个测试条件正好覆盖定理要求，对所有圆周连续函数一致收敛，也就是所有实连续 $2\pi$ 周期函数的一致收敛。无需单独再测试恒等于一的平方模表达式。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5** 令 $X\sim\operatorname{Bin}(n,x)$。由 Hölder 条件与 Jensen 不等式（$u\mapsto u^{\beta/2}$ 凹），
$$
 \begin{aligned}
 |B_nf(x)-f(x)|
 &\le A\mathbb E|X/n-x|^\beta\\
 &\le A[\mathbb E(X/n-x)^2]^{\beta/2}
 =A[x(1-x)/n]^{\beta/2}\\
 &\le A(4n)^{-\beta/2}.
 \end{aligned}
$$
对 $x$ 取上确界得到结论。概率表示使这里直接使用已知 Hölder 模，而不再付出一般模连续性估计中的额外常数二。

</div>

## 第三十八章

[返回本章](38_moment_asymptotics_and_kantorovich_saturation.md)

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** 对一次函数，$K_nf(x)=\mathbb E T=(nx+1/2)/(n+1)$。所以
$$
 K_nf(x)-x=\frac{1/2-x}{n+1},\qquad
 \|K_nf-f\|_\infty=\frac1{2(n+1)}.
$$
乘以 $n$ 后一致趋于 $1/2-x$，与 (38.3) 中 $f'=1,f''=0$ 的结果完全一致。它不像通常的 Bernstein 算子那样精确再现一次函数。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** 使用 $T^2-x^2=2x(T-x)+(T-x)^2$，
$$
 n(K_nf(x)-x^2)
 =2xn\,\mathbb E(T-x)+n\,\mathbb E(T-x)^2
 \longrightarrow2x(1/2-x)+x(1-x)=2x-3x^2.
$$
两个中心矩的收敛均一致，所以结果一致。另一方面 $f'(x)=2x,f''(x)=2$，直接代入 (38.3) 得完全相同的极限，核对了一阶漂移和二阶扩散系数。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 取 $x=1/2$ 后漂移分子 $1/2-x=0$，故 $\mathbb E(T-1/2)=0$。二阶中心矩为
$$
 \mathbb E(T-1/2)^2=\frac{n/4+1/12}{(n+1)^2}.
$$
乘以 $n$ 后趋于 $1/4$。此处输入位置与全区间对称中心一致，所以额外区间平移的均值恰抵消分母改为 $n+1$ 的漂移，但二项分布和区间平均的方差仍在。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** $f'=1-2x$、$f''=-2$。代入主偏差得到
$$
 \mathcal A f=(1/2-x)(1-2x)-x(1-x)
 =\frac12-3x+3x^2.
$$
它在两个端点都等于 $1/2$，在 $x=1/2$ 达最小值 $-1/4$，故其一致范数为 $1/2$。由于定理 38.3 给一致收敛，范数也收敛，故
$$
 \lim_{n\to\infty}n\|K_nf-f\|_\infty=\|\mathcal Af\|_\infty=\frac12.
$$
这里主偏差并非在整个区间都有同一个符号。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** Bernstein 的随机变量为 $T=X/n$，因此 $\mathbb E(T-x)=0$、$\mathbb E(T-x)^2=x(1-x)/n$。由命题 38.2 对独立中心化 Bernoulli 和四阶矩的计算，$\sup_x\mathbb E(X-nx)^4=O(n^2)$，除以 $n^4$ 得 $\sup_x\mathbb E(T-x)^4=O(n^{-2})$。取尺度 $r_n=n$，满足定理 38.1 的全部条件，且极限漂移 $b=0$、扩散 $a=x(1-x)$。所以
$$
 n(B_nf-f)\longrightarrow\tfrac12x(1-x)f''(x)
$$
对每个 $C^2$ 函数一致成立。这正是普通 Bernstein 渐近公式，与 Kantorovich 相比少了额外的一阶漂移项。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 平移作用在指数函数上为乘 $e^{ikh}$，所以
$$
 \Delta_h^r e^{ikx}=(e^{ikh}-1)^r e^{ikx},
 \qquad \|\Delta_h^r e^{ikx}\|_\infty
 =\big(2|\sin(kh/2)|\big)^r.
$$
若 $|k|t\le\pi$，正弦在所考察的非负半区间单调递增，故模量为 $(2\sin(|k|t/2))^r$；若 $|k|t\ge\pi$，可选择 $|h|=\pi/|k|$ 达到最大值 $2^r$。特别地，小 $t$ 时它与 $|k|^rt^r$ 渐近等价。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** 若 $0<c\le1$，直接由模量单调性得到所求估计。若 $c>1$，对任意 $|h|\le ct$，取 $q=\lceil c\rceil$、$\eta=h/q$，则 $|\eta|\le t$。由引理 39.1 证明中的算子因式分解得到
$$
 \|\Delta_h^r f\|_\infty\le q^r\|\Delta_\eta^r f\|_\infty
 \le\lceil c\rceil^r\omega_r(f,t)_\infty.
$$
对 $h$ 取上确界，合并两个情形即得注记中的统一系数。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 因 $\sin t/\sin(t/2)=2\cos(t/2)$，其四次幂为
$$
 16\cos^4(t/2)=6+8\cos t+2\cos(2t).
$$
在 $[-\pi,\pi]$ 上积分为 $6\cdot2\pi=12\pi$，故
$$
 K_{2,2}(t)=\frac{6+8\cos t+2\cos(2t)}{12\pi}.
$$
尽管余弦系数形式不明显显示非负性，它来自余弦四次幂，因此始终非负且积分为一。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 取 $r=2$，二项式系数给出
$$
 J_{m,2}f(x)=\int_{-\pi}^\pi K_{m,s}(t)
       [2f(x+t)-f(x+2t)]\,dt.
$$
由核归一化，$f(x)$ 可移到同一积分内，从而
$$
 f(x)-J_{m,2}f(x)
 =\int_{-\pi}^{\pi}K_{m,s}(t)
 [f(x+2t)-2f(x+t)+f(x)]\,dt.
$$
括号内正是 $\Delta_t^2 f(x)$，二阶差分的符号因 $(-1)^2=1$ 与误差方向一致。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 取零多项式，误差为一，所以最优误差不超过一。若存在实三角多项式 $P$ 次数至多 $n$、误差严格小于一，则在 $x_j=j\pi/(n+1)$（$j=0,\ldots,2n+1$）处，原函数依次取 $(-1)^j$，故 $P(x_j)$ 必严格交替正负。考虑最后一个点和绕回首点，连续性迫使 $P$ 在一周内至少有 $2n+2$ 个不同零点。

非零 $n$ 次三角多项式一周至多有 $2n$ 个零点：将其写成 Laurent 多项式并乘 $z^n$（$z=e^{ix}$），得到次数至多 $2n$ 的非零普通多项式。$P$ 又不可能恒零，因为在峰谷处严格有符号。矛盾。若容许复三角多项式，取其实部不会增大对实函数的误差，亦归于同一反证。故误差恰为一。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1** 引理 40.1 在 $r=1,2$ 时分别给出
$$
 \|P'\|_\infty\le en\|P\|_\infty,\qquad
 \|P''\|_\infty\le2en^2\|P\|_\infty .
$$
对 $P(x)=\sin(nx)$，$\|P\|_\infty=1$，且 $P'=n\cos(nx)$、$P''=-n^2\sin(nx)$，真实导数范数分别为 $n$ 与 $n^2$。这个例子说明关于 $n$ 的指数不可改进，但引理采用的常数并不锐。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2** 取 $r=2$，由所给误差界，
$$
 \sum_{j=1}^J 2^{2j}E_{2^{j-1}}
 \le C\sqrt2\sum_{j=1}^J2^{3j/2}
 \le C'2^{3J/2}.
$$
在定理 40.2 中乘以 $2^{-2J}$ 之后得到 $O(2^{-J/2})$，末项 $E_{2^J}$ 本身也为该阶，而 $2^{-2J}E_0$ 更小。故 $\omega_2(f,2^{-J})_\infty=O(2^{-J/2})$。对任意足够小的 $t$，选 $2^{-J-1}<t\le2^{-J}$，由单调性推广得到 $O(t^{1/2})$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3** 因为 $E_{2^{j-1}}\le C2^{-r(j-1)}$，故每个加权项 $2^{jr}E_{2^{j-1}}\le C2^r$，其总和至多 $C2^rJ$。逆界因此给出
$$
 \omega_r(f,2^{-J})_\infty\le C'2^{-Jr}(1+J).
$$
对 $2^{-J-1}<t\le2^{-J}$，有 $2^{-J}<2t$ 且 $J\le\log_2(1/t)$，由单调性和代入得到 $\omega_r(f,t)_\infty=O(t^r(1+\log(1/t)))$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4** 由 $T_{n+1}(\cos\theta)=\cos((n+1)\theta)$，命题 40.4 将次数至多 $n$ 的代数最佳误差变成同次数三角最佳误差。后者由习题 39.5 已证明恰为一。直接地在 $n+2$ 个点 $x_j=\cos(j\pi/(n+1))$ 处，目标函数值依次交替为正负一；若代数多项式误差严格小于一，它必须在相邻点间各有一个零点，从而至少有 $n+1$ 个不同零点，亦构成矛盾。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5** $\cos x$ 本身属于 $\mathcal T_1$，故对 $n\ge1$，最优误差为零。另一方面，取指数函数的实部得到
$$
 \Delta_h^r\cos x
 =\operatorname{Re}\big((e^{ih}-1)^re^{ix}\big).
$$
对实 $x$ 取上确界正好等于该复系数的模，因此当 $0<t\le\pi$，
$$
 \omega_r(f,t)_\infty=(2\sin(t/2))^r\sim t^r .
$$
所以即使最优逼近误差从某一阶起恒为零，固定 $r$ 次的差分也通常不会比 $t^r$ 更快衰减。要测量更高正则性，需要提高所考察的差分阶数。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

取 $u(t)=\sin(\pi t/(2h))$。由 $\sin^2 v=(1-\cos(2v))/2$ 和 $\cos^2 v=(1+\cos(2v))/2$，在 $[0,h]$ 的两个平方积分都为 $h/2$。求导时再乘 $\pi/(2h)$，故 $\int_0^h|u'|^2=(\pi/(2h))^2h/2$。于是 (41.1) 两侧相等，不能给右侧换上更小的通用常数。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

等距时 $\ell_j=\Delta=2\pi/M$，$w_j=1/M$，所以 (41.4) 的上下因子为 $1-2n/M$ 和 $1+2n/M$。但若实际展开 $|p|^2=\sum_{r,s=-n}^n c_r\overline{c_s} e^{i(r-s)\theta}$，样本平均中 $r=s$ 的项保留；其余项满足 $0<|r-s|\le2n<M$，因此整周期几何和为零。这样精确得到 $\|Jp\|_w^2=\sum_r|c_r|^2$。一般间隔界只用最坏空隙，并未使用这一消去性。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

三个独特节点足以唯一确定次数不超过一的三角多项式。对 $p(\theta)=\sin\theta$，在 $0$ 和 $\pi$ 的值为零，在 $\pi+\eta$ 的值为 $-\sin\eta$。这个节点两侧的空隙是 $\eta$ 与 $\pi-\eta$，权重恰为 $1/4$，所以 $\|Jp\|_w^2=\sin^2\eta/4$，而连续 $\|p\|_2^2=1/2$。令 $\eta\downarrow0$，离散能量与连续能量之比趋零。每组节点各自单射，但不能有独立于 $\eta$ 的正下界。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

改变的是 $\ell_0$ 和 $\ell_1$，它们分别为 $5\pi/12$ 和 $\pi/4$。其他间隔仍为 $\pi/3$。按顺序把相邻空隙两两相加后除以 $4\pi$，得
$$
 (w_0,w_1,w_2,w_3,w_4,w_5)
  =\left(\frac3{16},\frac16,\frac7{48},\frac16,\frac16,\frac16\right).
$$
总和为一。因 $n=2$ 且 $\Delta=5\pi/12$，所以 $n\Delta/\pi=5/6$，式 (41.4) 给出因子 $1/6$ 和 $11/6$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

节点 $\theta_j=2\pi j/M$ 均有 $g(\theta_j)=1$，所以 $Sg=1$。由于 $g=e^{iM\theta}$ 和常数 $1$ 正交且范数都为一，$\|g-Sg\|_2=\sqrt2$。而 $\|g'\|_2=M$，一般半间隔误差界给 $(\Delta/\pi)\|g'\|_2=2$，量级正确。这里不是用一列加密网格采样同一个固定函数：随 $M$ 增加，$g$ 的频率和导数范数也增加。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

取 $\|v\|_2=1$ 使 $\|Jv\|_w=\alpha$，这样的 $v$ 由有限维单位球的紧性存在。若真值为 $p_0$，设 $e=(\delta/\alpha)Jv$，则 $\|e\|_w=\delta$ 且 $Jp_0+e=J(p_0+(\delta/\alpha)v)$。数据恰落在 $\operatorname{ran}J$，由单射性，最小二乘解正是 $p_0+(\delta/\alpha)v$。故任意方向噪声的最坏误差为 $\delta/\alpha$，而不只是小于这一值。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

$\eta=1/(32\pi)<\pi/16$，所以 (42.3) 的弧段互不交叠。代入 $n=4$、$M=16$ 得
$$
 \varepsilon=4\sqrt{\frac{2\pi}{16\cdot32\pi}}=\frac14.
$$
保留下界 $3/4$ 与上界 $5/4$。因此样本误差至连续 $L^2$ 误差的放大至多为 $4/3$，而正规方程矩阵的条件数至多为 $(5/3)^2$。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

这里 $D=2n+1=7$。$M=8$ 时删一个节点，最小样本能量比是 $1-7/8=1/8$，因此最小奇异值为 $1/\sqrt8$。第 1 题说明最坏放大率恰为 $\sqrt8$。$M=7$ 时删一个节点，最小能量比为零，采样映射不单射；此时没有声称可唯一重建的理由。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

记 $E=\|f-p_0\|_\infty$。对任意 $q\in\mathcal T_n$，系数的 Cauchy–Schwarz 给出 $\|q\|_\infty\le\sqrt D\|q\|_2$。所以
$$
 \|\widehat p-f\|_\infty
 \le E+\sqrt D\|\widehat p-p_0\|_2
 \le E+\frac{\sqrt D}{\alpha}(E+\|e\|_w).
$$
点值界在平移的 Dirichlet 核上可取等号。若没有使用更多信息，不能在这个推导里直接删去 $\sqrt D$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

在正交基 $(e^{i\ell\theta})_{\ell=-n}^n$ 下，令 $B$ 为被删掉的两行采样矩阵，第 $a$ 行是 $M^{-1/2}(e^{i\ell\theta_a})_\ell$。完整网格的 Gram 矩阵为 $I$，因此余下的是 $I-B^*B$。$B^*B$ 的最大特征值等于 $BB^*$ 的最大特征值，二者都是 $\|B\|^2$。后者的对角元都是 $D/M$，两个非对角元共轭且模为 $|D_n(\theta_j-\theta_k)|/M$。故最小剩余能量比为
$$
 1-\lambda_{\max}(B^*B)=1-\frac{D+|D_n(\theta_j-\theta_k)|}{M}.
$$
在 $n=1,M=6$ 时，$D_1(t)=1+2\cos t$。若间距为 $\pi$，所得比值为 $1-(3+1)/6=1/3$；间距为 $\pi/3$ 时则为 $1-(3+2)/6=1/6$。本例删相邻节点比删对置节点使重建条件更差。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

$r'(x)=3x^2-3/4$，所以极值只可能出现在两端和 $\pm1/2$。按 $-1,-1/2,1/2,1$ 的次序，$r$ 的读数是 $-1/4,1/4,-1/4,1/4$，范数为 $1/4$。$\sigma v$ 在这些点上为 $0,1/2,-3/2,2$，故沿 $v$ 的向右导数为 $2$，沿 $-v$ 的为 $3/2$。取反把最大值变成了最小值的相反数，而不是原最大值的相反数。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

第 1 题的四点有等幅交错，故由交错定理 $p_*(x)=3x/4$。若依次删去 $-1,-1/2,1/2,1$，其余三点目标值取 $-\sigma$，插值得
$$
 q_0=-4x^2+2x+1,\quad q_1=-2x^2-x+2,\quad
 q_2=2x^2-x-2,\quad q_3=4x^2+2x-1.
$$
可直接在各自保留的三个点代入验证。对每个二次式比较两端与顶点，四个范数依次为 $5,17/8,17/8,5$，故式（43.3）给 $c_f=1/5$。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

函数的范数为 $1$，而 $-\varepsilon,0,\varepsilon$ 是等幅交错点，所以 $p_*=0$。取单位方向 $q(x)=x$，全接触集恰是这三个点，$-\sigma(x)q(x)$ 的读数为 $\varepsilon,0,-\varepsilon$，故 $B(q)=\varepsilon$。由式（43.2）得 $c_f\le\varepsilon$。让 $\varepsilon$ 任意小就排除了共同的正下界。这说明函数逐个有强唯一性，和一整个函数族有统一的强唯一常数，是两回事。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

假设 $\|g-p\|_\infty\le E_n(g)+\eta$。由三角不等式
$$
 \|f-p\|_\infty
 \le \delta+E_n(g)+\eta \le E_n(f)+2\delta+\eta .
$$
第二步用 $p_*(f)$ 作为近似 $g$ 的候选。另一方面式（43.2）给 $\|f-p\|_\infty\ge E_n(f)+c_f\|p-p_*(f)\|_\infty$。联立，所求距离不超过 $(2\delta+\eta)/c_f$。优化容差只在候选 $p$ 的误差上用一次，数据误差则在两次比较中分别出现。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

二者分别在端点取 $+1$、在零点取 $-1$，故 $p_*=0$、$E=1$。对 $f_1$ 的负接触集是 $\{0\}$，可写成 $[-\rho,\rho]$ 中 $\rho=0$ 的情形；对 $f_2$ 则为 $\rho=1/2$。正接触集都只有两个端点。写 $\beta=|b|$，于是
$$
 B(q)=\max\{-a+\beta,a+\rho\beta\},\qquad
 \|q\|_\infty=|a|+\beta .
$$
若 $a\le0$，比值为 $1$；若 $\beta=0$ 也为 $1$。其余情形令 $a/\beta$ 从零增加，比值先为 $(1-a/\beta)/(1+a/\beta)$，不断下降；从两项相等起，变成 $(a/\beta+\rho)/(1+a/\beta)$，不断上升。极小在 $a/\beta=(1-\rho)/2$，比值为 $(1+\rho)/(3-\rho)$。分别代入得 $c_{f_1}=1/3$、$c_{f_2}=3/5$。额外的接触点不是多余的，它们提高了最优常数。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

接触点为 $-1,0,1$，符号 $+,-,+$。对 $v=x$，带符号值是 $-1,0,1$，故向右导数是 $1$；对 $-x$ 则是 $1,0,-1$，向右导数仍是 $1$。因此沿 $x$ 的向左差商极限为 $-1$，与向右不同。对 $v=1-2x^2$，带符号值全为 $-1$，故向右导数是 $-1$。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

在三处交错点，$v$ 的值为 $1,0,1$，故 $d_v=1/2$。式（44.3）给 $q_v$ 在三点均为 $1/2$，即 $q_v=1/2$。对 $t\ge0$，函数 $x^2+t x^4$ 从 $0$ 增至 $1+t$ 随 $|x|$ 单调，常数 $(1+t)/2$ 的误差振幅为 $(1+t)/2$，并在 $-1,0,1$ 等幅交错，因而就是最佳一次以下逼近。误差和多项式在该侧的差商均为 $1/2$，与方向公式一致。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

交错加权值为 $(-3)/4-1/2+5/4=0$，故误差方向为零。式（44.3）便要求 $q_v$ 在三点保留 $v$ 的值，唯一的一次式是 $q_v(x)=1+4x$。证明所需的是扰动在整个紧区间连续，不需要它的导数；在这三个位置取何值，已决定了本题的一阶答案。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

$v$ 在三个接触点都为零，所以方向公式给误差方向 $0$。实际上，用第二十九章的交错泛函读出 $L(f+tv)=L(f)=1/2$，这就给每个 $t$ 的下界。另一方面，候选 $p=1/2$ 的残差 $r_t=x^2-1/2+t x(1-x^2)$ 满足
$$
 r_t(x)\le \tfrac12-(1-x^2)(1-|t|)\le \tfrac12,\qquad
 r_t(x)\ge -\tfrac12+x^2-|t||x|\ge -\tfrac12-t^2/4.
$$
后一步配方即可。故候选最大误差至多 $1/2+t^2/4$。这是量级上界，不等于证明二次系数为 $1/4$，因为最优多项式也能随 $t$ 改变。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

当 $t\ne0$，若 $p$ 遍历 $\mathcal P_n$，则 $(p-f)/t$ 也遍历 $\mathcal P_n$，因此
$$
 \min_p\|f+tv-p\|_\infty
 =|t|\min_q\|v-q\|_\infty=|t|E_n(v).
$$
$t=0$ 时两侧为零。两侧差商极限能一致当且仅当 $E_n(v)=0$；有限维空间 $\mathcal P_n$ 在一致范数下闭，故等价于 $v\in\mathcal P_n$。此时导数为零。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

由 $(\rho+\rho^{-1})/2=a$ 解出 $\rho=a+\sqrt{a^2-1}>1$；另一个根小于一，不是外椭圆参数。短半轴是 $(\rho-\rho^{-1})/2=\sqrt{a^2-1}$。当 $\rho>1$ 增大，长半轴和短半轴同时严格增加。因此原椭圆的点都严格满足新椭圆的内部不等式，内部确实扩大。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

在 $|w|=\rho$ 上使用 $T_n(J(w))=(w^n+w^{-n})/2$，绝对值至多 $(\rho^n+\rho^{-n})/2$，取 $w=\rho$ 等号成立。最大模原理给出闭椭圆上同一个范数。由于 $\|T_n\|_{[-1,1]}=1$，假想估计要求 $(\rho^n+\rho^{-n})/2\le C s^n$；若 $s<\rho$，则左边除以 $s^n$ 趋向无穷，矛盾。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

对任意 $x<-1$，把正实轴结论应用到 $q(z)=p(-z)$ 在 $-x$ 处的值，得到 $|p(x)|\le T_n(-x)\|p\|_{[-1,1]}=|T_n(x)|\|p\|_{[-1,1]}$。在 $x=5/4$，平方方程的外根为二。$x^n$ 的值为 $(5/4)^n$，根增长因子就是 $5/4$；而 $T_n(x)=(2^n+2^{-n})/2$，根增长因子为二。虽然二者的区间范数都为一，离开区间后的指数速度并不同。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

设 $b=(\rho-\rho^{-1})/2$。椭圆的短半轴为 $b$，所以闭圆盘 $|z|\le b$ 在 $E_\rho$ 内。Cauchy 导数估计和 Bernstein–Walsh 给

$$
|p'(0)|\le b^{-1}\|p\|_{E_\rho}
\le b^{-1}\rho^n\|p\|_{[-1,1]} .
$$

当 $\rho=1+1/n$ 时，$\rho^n\le e$ 且 $b=(2n+1)/(2n(n+1))\ge1/(2n)$。代入得所求上界。这个选择说明，即使用不求最优的复域增长界，也能在区间中点得到随次数线性增长而非平方增长的导数控制。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

$T_n$ 的首项系数是 $2^{n-1}$（可由三项递推或 $T_n(J(w))$ 比较最高 Laurent 项看出）。首一 $p$ 满足 $|p(x)|/x^n\to1$，而实轴上界为 $T_n(x)\|p\|_{[-1,1]}/x^n$，其极限为 $2^{n-1}\|p\|_{[-1,1]}$。因而范数至少为 $2^{1-n}$。取 $2^{1-n}T_n$ 就是首一且达等的例子。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

两个极点是 $i,-i$。它们首先落在短半轴为一的椭圆上，即 $(\rho-\rho^{-1})/2=1$，解得 $\rho_*=1+\sqrt2$。更小的椭圆不含极点；若向更大椭圆解析延拓，延拓函数乘 $1+z^2$ 应仍恒为一，但在极点取值却为零，矛盾。根上极限为 $(1+\sqrt2)^{-1}=\sqrt2-1$。另一方面，$f$ 为偶函数。若 $p$ 次数至多 $2m+1$，将其换成 $(p(x)+p(-x))/2$ 后次数至多 $2m$，一致误差不增；结合两个逼近空间的包含关系得 $e_{2m+1}=e_{2m}$。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

任何 $E_\rho^\circ$（$\rho>1$）都含原点的一个邻域，若延拓存在，实轴上的限制在零点可导，但 $|x|$ 在零点的左右导数分别为 $-1,1$。所以 $\rho_*=1$，根上极限等于一。连续函数可以由多项式一致逼近，故其误差仍趋零；根上极限为一只否定有底数严格小于一的统一几何误差界，并不否定收敛。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

椭圆内 $\operatorname{Re} z$ 最大时达到右端点 $(\rho+\rho^{-1})/2$，故 $M_\rho=\exp((\rho+\rho^{-1})/2)$。取 $\rho=2n$ 后，

$$
e_n(e^x)\le
\frac{2\exp(n+1/(4n))}{2n-1}\,(2n)^{-n}.
$$

取 $n$ 次根，前面的指数贡献趋于 $e$，线性除数的 $n$ 次根趋于一，余因子 $1/(2n)$ 趋零，因此根上极限为零。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

记 $t=\log(1/r)>0$，由 $a=(r+r^{-1})/2$ 得 $1+\epsilon=\cosh t$，故当 $\epsilon$ 小时 $\epsilon=t^2/2+O(t^4)$，即 $t\sim\sqrt{2\epsilon}$。几何因子 $r=e^{-t}$ 因而趋近一。固定的逼近次数 $n$ 只能提供约 $e^{-n\sqrt{2\epsilon}}$ 的几何因子；这里讨论的是指数速率，误差的前置常数也可能随 $\epsilon$ 变化。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

以 $F$ 表示延拓。用 $s$ 取代正文的 $r$，并从 $n+1$ 开始求增量的几何尾和，得 $\|F-p_n\|_{E_s}\le C_s(s/\rho)^n$。$E_r$ 是 $E_s^\circ$ 内的紧集，故存在 $\delta>0$，以其中任一点为中心的半径 $\delta$ 的闭圆盘仍包含在 $E_s^\circ$。Cauchy 估计在每一个这样的圆盘上给

$$
\|F'-p_n'\|_{E_r}\le \delta^{-1} C_s(s/\rho)^n .
$$

这同时证明导数一致收敛和所要求的速率；若只知道区间上的一致误差而没有次数控制，不能用此法直接转移到复域导数。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

取 $x_0=-1,x_1=-1/2,x_2=1$。累积长度在 $[-1/2,1/2]$ 上都为 $1/2$，因为这一段中没有新的集合长度，所以可以用左端 $-1/2$ 或右端 $1/2$ 作中间节点。无论选哪个，$F(x_j)-F(x_i)\le x_j-x_i$ 保证相邻距离至少 $1/2$，而两端之间至少等于累积总长度一。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

$|p(x)|^2=(x-a)^2+b^2$。若 $\epsilon<|b|$，子水平集为空；若 $\epsilon\ge|b|$，它是以 $a$ 为中心、半径 $\sqrt{\epsilon^2-b^2}$ 的闭区间，长度为 $2\sqrt{\epsilon^2-b^2}$。对于 $\epsilon>0$，首一界在 $n=1$ 时为 $2\epsilon$，等号恰在 $b=0$，即根在实轴上。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

因为 $T_n$ 的首项系数是 $2^{n-1}$，所求首一多项式为 $p(x)=2^{1-n}R^n T_n((x-a)/R)$。取 $\epsilon=2^{1-n}R^n$。$T_n$ 在 $[-1,1]$ 模至多一，在区间外模严格大于一（用 $T_n(\cosh t)=\cosh(nt)$ 及奇偶性），故子水平集恰为 $[a-R,a+R]$。其长度 $2R$ 与 $2^{2-1/n}\epsilon^{1/n}=2R$ 一致。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

设 $q(t)=T_n(2t/m-1)$。在递增的极值点，$q(b_j)=(-1)^{n-j}$。分母 $\prod_{i\ne j}(b_j-b_i)$ 恰有 $n-j$ 个负因子，所以在比较 Lagrange 展开的最高次系数时，各项都是 $\prod_{i\ne j}|b_j-b_i|^{-1}$。另一方面，$q$ 的首项系数为 $2^{n-1}(2/m)^n=2^{2n-1}/m^n$。两种读法相等即得和式，而无需求出任何一个分母的精确值。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

取 $K=\{x\in\overline I:|p(x)|\le M\}$，由连续性它闭且有界。$E\setminus K$ 是零测集，故 $|K|\ge |E|>0$。在 $K$ 上按累积长度选节点，所有节点都满足 $|p(x_j)|\le M$；节点未必属于原来的 $E$，但必然属于从已知数据界推出来的同一个闭子水平集。用 $|K|$ 得到的插值界 更强，因而也能用 $|E|$ 给出统一估计。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

这里 $M=1$，且 $U$ 在 $[-1,1]$ 均匀，故

$$
\mathbb E|p(U)|^{-q}=\int_0^1u^{-nq}\,du
=\frac1{1-nq}\quad(0<q<1/n),
$$

当 $q\ge1/n$ 时该积分发散。又 $\mathbb E\log(1/|p(U)|)=n\int_0^1-\log u\,du=n$。所以对于全部次数至多 $n$ 的非零多项式，负阶矩的统一可积指数不能越过 $1/n$。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

在 $x=-1$ 附近，$|p(x)|^{-q}$ 与 $(x+1)^{-2q}$ 相差有界的正因子，单侧可积要求 $q<1/2$。在 $x=1/2$ 附近，条件为 $q<1/3$；远离两个零点没有其他限制。两处都可积的充要条件是 $0<q<1/3$，因此决定阈值的是内部的三重零点。端点单侧与内点双侧的差别只影响积分常数，不改变对应重数的幂次门槛。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

对数导数为 $n/(1-\tau)-1/(r\tau)$。唯一驻点满足 $nr\tau=1-\tau$，即

$$
\tau=\frac1{1+nr}.
$$

对数二阶导数 $n/(1-\tau)^2+1/(r\tau^2)$ 为正，且因子在两端趋于无穷，所以这是最小点。固定 $r$ 时，次数越高，得到的最优比例越小：在这条估计中，高次外推对好集合长度缩小所受的惩罚，以 $n$ 次幂增长。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

取对数，$\log(G/M)=-L^{-1}\int_I\log(M/|p(x)|)\,dx$。因此 $G/M\ge e^{-n(1+\log(2e))}=(2e^2)^{-n}$。对 $p=x^n$ 的例子，对数损失的精确平均为 $n$，故精确比值为 $e^{-n}$，比普适下界大。这个比较说明对数估计正确反映了次数在指数中的位置，但没有声称其普适常数最优。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

$2x+1$ 在 $E$ 上走完 $[-1,1]$，所以 $\|p_n\|_E=1$。而在 $x=1$，参数是三，外部根为 $3+\sqrt8$。因此

$$
p_n(1)=\frac{(3+\sqrt8)^n+(3-\sqrt8)^n}{2},
\qquad |p_n(1)|^{1/n}\longrightarrow 3+\sqrt8>1.
$$

如果统一定范常数只允许次指数增长，就会被这组多项式违反，尽管已知集合的长度始终是全区间的一半。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

$x_j=\pm1/\sqrt2$。数据 $t$ 是奇的，反射后由唯一性知插值也是奇的，设为 $a x+b x^3$。在正节点须满足 $a+b/2=1$ 与 $a+3b/2=0$，得 $a=3/2$、$b=-1$，所以 $H_2(t)=(3/2)x-x^3$。其导数在两个节点都为 $3/2-3/2=0$，且代入值为 $x_j$。二次数据在两节点都是 $1/2$，所以 $H_2(t^2)\equiv1/2$，导数也满足要求。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

$T_n(1)^2=1$，$|x_j-1|=1-x_j>0$，于是

$$
h_j(1)|x_j-1|=(1-x_j)(1-x_j)/(n^2(1-x_j)^2)=1/n^2.
$$

求和给 $1/n$。在 $x=-1$，$T_n(-1)^2=1$、$1-x x_j=1+x_j=|x_j+1|$，每项仍是 $1/n^2$，故有相同结果。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

令 $d_j=|x_j-x|^2$，将 $h_j(x)\ge0$ 看成总和为一的权。$r\mapsto r^{\beta/2}$ 在 $[0,\infty)$ 凹，Jensen 不等式给

$$
\sum_j h_j(x)d_j^{\beta/2}\le\left(\sum_j h_j(x)d_j\right)^{\beta/2}
=(T_n(x)^2/n)^{\beta/2}.
$$

若 $|f(t)-f(x)|\le L|t-x|^\beta$，在误差和内先取绝对值再用上式，得到 $\|H_nf-f\|_\infty\le L n^{-\beta/2}$。这是简单的二次矩界；当 $\beta=1$ 时正文的一次绝对矩给出更强的上界。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

距离 $\pi/2$ 的角度差大小依次为 $\gamma_k=(k+\tfrac12)\pi/n$，$k=0,\ldots,m-1$，每个出现两次。于是

$$
(H_n|\cdot|)(0)=\frac{2}{n^2}\sum_{k=0}^{m-1}\frac1{\sin\gamma_k}.
$$

在此范围有 $2\gamma_k/\pi\le\sin\gamma_k\le\gamma_k$，故上式介于 $(2/(\pi n))\sum_{k=0}^{m-1}(k+\tfrac12)^{-1}$ 与 $(1/n)\sum_{k=0}^{m-1}(k+\tfrac12)^{-1}$。第零项为 $2$，其余由调和级数的积分比较得到和与 $1+\log n$ 同阶。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

$x_j>0$ 且 $x>1/x_j$ 时，$1-x x_j<0$。因为 $1/x_j>1$，$x$ 不可能是 Chebyshev 节点，平方商严格为正。因此 $h_j(x)<0$。取 $f=\ell_j^2$，它处处非负且节点数据是 $\delta_{ij}$，故 $H_nf=h_j$。这个负值发生在所有节点所在区间之外，与区间内的正性不矛盾。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

$R_f(x,t)=1$，并且 $n^{-1}\sum_j(1-x x_j)=1$。代入 50.2 可得

$$
H_n(t^2)(x)=x^2-\frac{2x}{n}T_n(x)T_{n-1}(x)+\frac1n T_n(x)^2.
$$

在零点，$T_n(0)=\cos(n\pi/2)$，故误差为 $1/n$ 当 $n$ 偶、为零当 $n$ 奇。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

$t^3-x^3-3x^2(t-x)=(t-x)^2(t+2x)$，故 $R_f=t+2x$。在角度的均匀测度下，$\cos\theta$ 的一、二阶矩为 $0,1/2$，所以 $A_f(x)=2x-x/2=3x/2$。Chebyshev 节点也有 $\sum_j x_j=0$；对 $n\ge2$，等距角度上的 $\sum_j e^{2i\theta_j}=0$，于是 $n^{-1}\sum_j x_j^2=1/2$。权项 $(1-x x_j)(x_j+2x)$ 是 $x_j$ 的二次式，故离散平均与积分相同。对 $x=\pm1$，利用 $T_n(x)^2=1$ 与 $T_n(x)T_{n-1}(x)=x$，得到 $n(H_n f(x)-f(x))=-3x+3x/2=-3x/2$。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

$f=t$ 时 $R_f=0$，极限是 $-\frac12\int_{-1}^1 x\,dx=0$，而且对每个 $n$ 误差函数本身是奇函数，积分早已为零。$f=t^2$ 时 $A_f=1$、$f'=2x$，极限是 $\int_{-1}^1(1/2-x^2)\,dx=1/3$。第二个极限不是均方误差，而是有符号误差在区间上的积分。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

$x=1/2$ 对应 $\theta=\pi/3$，一次数据的缩放误差为 $-\cos(n\pi/3)\cos((n-1)\pi/3)$。把 $n$ 增加三，两因子同时变号，所以乘积周期为三。$n\equiv0,1\pmod3$ 时值都是 $-1/2$；$n\equiv2\pmod3$ 时为 $1/4$。于是只有两个不同的子序列极限值，但没有单一极限。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

记 $M_2=\|f''\|_\infty$、$M_3=\|f'''\|_\infty$。由余项积分，$|R_f|\le M_2/2$，且将 $t$ 从 $t_1$ 改到 $t_2$ 造成的差至多 $M_3|t_1-t_2|\int_0^1s(1-s)\,ds=M_3|t_1-t_2|/6$。因为 $\cos\theta$ 在角度区间上是 $1$-Lipschitz，$(1-x\cos\theta)R_f(x,\cos\theta)$ 的 Lipschitz 常数对 $x$ 一致不超过 $L=M_2/2+M_3/3$。每个宽度为 $\pi/n$ 的单元内，与中点函数值的平均差至多 $L\pi/(4n)$，合并得到中点平均与 $A_f$ 的差为 $O_f(1/n)$。再乘 $T_n(x)^2\le1$ 就给出缩放公式的所需余项。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

记 $\mu=nx$，下降阶乘矩为 $\mathbb EK^{\underline r}=\mu^r$。从 $K^2=K^{\underline2}+K$、$K^3=K^{\underline3}+3K^{\underline2}+K$ 得

$$
\begin{aligned}
S_n(t^2)(x)&=(\mu^2+\mu)/n^2=x^2+x/n,\\
S_n(t^3)(x)&=(\mu^3+3\mu^2+\mu)/n^3=x^3+3x^2/n+x/n^2.
\end{aligned}
$$

首阶缩放偏差分别为 $x$ 和 $3x^2$，恰合 $xf''(x)/2$。三次函数虽超出 51.3 的全局有界二阶导数条件，但这里的精确多项式计算本身已证明它的局部首阶公式。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

除了前两题用过的展开，还有 $K^4=K^{\underline4}+6K^{\underline3}+7K^{\underline2}+K$，所以 $\mathbb E K^4=\mu^4+6\mu^3+7\mu^2+\mu$。由平移四次矩，

$$
\mathbb E(K-\mu)^4=\mathbb E K^4-4\mu\mathbb E K^3
+6\mu^2\mathbb E K^2-4\mu^3\mathbb E K+\mu^4
=3\mu^2+\mu.
$$

代入 $\mu=nx$ 并除以 $n^4$，得到 $3x^2/n^2+x/n^3$。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

用正性与 Hölder 条件先得 $|S_nf(x)-f(x)|\le L\mathbb E|Y-x|^\beta$。函数 $t^{\beta/2}$ 在非负轴凹，故 Jensen 不等式给

$$
|S_nf(x)-f(x)|\le L(\mathbb E|Y-x|^2)^{\beta/2}
=L(x/n)^{\beta/2}.
$$

在 $x\le R$ 时，它随 $n$ 一致趋零；但令 $x$ 也随 $n$ 增至同阶乃至更大，上界就不再趋零。因此结论本身不推出全半轴一致收敛。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

$f(x_n)=\cos(2\pi c n)=1$。生成函数的实指数为 $2\pi c n^2(\cos(1/n)-1)\to-\pi c$；虚指数为 $2\pi c n+O(n^{-1})$，取指数的实部趋一乘上幅度 $e^{-\pi c}$。故 $|S_nf(x_n)-f(x_n)|\to1-e^{-\pi c}$。每个固定正整数 $c$ 都给 $\liminf_n\|S_nf-f\|_\infty\ge1-e^{-\pi c}$；再对这些下界取上确界得到 $\liminf_n\|S_nf-f\|_\infty\ge1$。此下界不声称已经计算精确极限。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

假设使得每个紧区间内的 $n(S_nf-f)$ 都一致趋零。由首阶公式，$xf''(x)/2=0$，所以每个 $x>0$ 都有 $f''(x)=0$，进而在 $(0,\infty)$ 为仿射函数，并由零处连续性延拓到整个半轴。反过来，$S_n$ 精确再现常数及一次函数，所以仿射函数的误差恒为零。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

在 $\mathbb E z^K=(1-x(z-1))^{-n}$ 的 $z=1$ 处求第 $r$ 阶导数，得到 $n(n+1)\cdots(n+r-1)x^r$。因此

$$
\begin{aligned}
\mathbb E Y^2&=x^2+\frac{x(1+x)}n,\\
\mathbb E Y^3&=\frac{(n+1)(n+2)x^3+3(n+1)x^2+x}{n^2}\\
&=x^3+\frac{3x^2(1+x)}n+\frac{x(1+x)(1+2x)}{n^2}.
\end{aligned}
$$

二次数据的首阶偏差是 $x(1+x)$，与 $x(1+x)f''(x)/2$ 一致。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

在零点附近令 $u=e^t-1$，矩生成函数的对数是 $-n\log(1-xu)$。用 $u=t+t^2/2+t^3/6+t^4/24+O(t^5)$ 代入 $n(xu+x^2u^2/2+x^3u^3/3+x^4u^4/4)+O(t^5)$。一阶项为 $nxt$；二阶与四阶的系数分别为 $n x(1+x)/2$ 与 $n x(1+x)(1+6x+6x^2)/24$。中心化 $K-nx$ 正是从对数中减去 $nxt$。当重新取指数时，没有一阶项，故四阶只由原四阶和二阶平方的一半组成。乘以 $4!$ 得

$$
\mathbb E(K-nx)^4
=n x(1+x)(1+6x+6x^2)+3n^2x^2(1+x)^2.
$$

最后除以 $n^4$，即为 52.1 的四次距离矩。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

令 $r(x)=(x+x^2)/(1+x^2)$，则 $r'(x)=(1+2x-x^2)/(1+x^2)^2$。正临界点 $1+\sqrt2$ 之前导数为正，之后为负，代入得到最大值 $(1+\sqrt2)/2$。由正性，对任意 $f$ 有 $|V_nf|\le\|f\|_w V_nw$，所以 $\|V_n\|_{w\to w}\le1+(1+\sqrt2)/(2n)$。取 $f=w$，其加权范数为一，且 $\|V_nw\|_w$ 恰为上述上界，故

$$
\|V_n\|_{w\to w}=1+\frac{1+\sqrt2}{2n}.
$$

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

根据矩恒等式，误差分别为 $x/n$ 和 $x(1+x)/n$，均非负。第一种除以 $w$ 后在 $x=1$ 达最大 $1/(2n)$；第二种由上一题得最大 $(1+\sqrt2)/(2n)$。所以两误差的加权范数都趋零，但对一般正 $x$ 且有限 $n$，两算子都没有精确再现二次函数。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

由于核正且总和为一，$|V_n f(x)|\le1$ 对所有 $x$。固定大 $R$ 后，对 $x>R$ 有 $|V_nf(x)-f(x)|/w(x)\le2/(1+R^2)$，可先压小。对 $0\le x\le R$，由局部一致收敛，分子一致趋零，且分母至少一。故加权一致误差趋零。52.4 中的 $x_n=2\pi n$ 虽产生不趋零的绝对误差，但在加权范数中同一误差除以 $1+4\pi^2 n^2$，不再构成障碍。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**解答。** 复数的平方可能不是非负实数，不能直接保留实数平方的不等式或其顺序。对固定点 $t_0$，若 $T'(t_0)\ne0$，取 $\lambda=\overline{T'(t_0)}/|T'(t_0)|$，则 $S=\operatorname{Re}(\lambda T)$ 是实三角多项式，次数不超过 $n$，且 $S'(t_0)=|T'(t_0)|$。因 $\|S\|_\infty\le\|T\|_\infty$，实 Bernstein 不等式给 $|T'(t_0)|=|S'(t_0)|\le n\|T\|_\infty$。导数为零时不等式也成立；对所有点取最大值得结论。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**解答。** 设 $M=\|T\|_\infty$。圆弧长度 $1/n$ 内，$|T|\ge M/2$，故 $\|T\|_1\ge M/(4\pi n)$。另一方面 $\|T\|_2^2\le M\|T\|_1$，所以

$$
\|T\|_2\le 2\sqrt{\pi n}\,\|T\|_1
$$

（范数均按 $dt/(2\pi)$ 计算）。若改用 $dt$ 记范数为 $N_p$，则 $N_2=(2\pi)^{1/2}\|T\|_2$、$N_1=2\pi\|T\|_1$，于是 $N_2\le\sqrt{2n}\,N_1$。两者的次数指数均为 $1/2$。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**解答。** 直接乘上复共轭，

$$
F_m(t)=\frac1{m^2}\sum_{j=0}^{m-1}\sum_{\ell=0}^{m-1}e^{i(j-\ell)t}.
$$

固定差 $k=j-\ell$，若 $|k|\le m-1$，共有 $m-|k|$ 个有序整数对；否则没有。因此第 $k$ 个 Fourier 系数是 $(m-|k|)/m^2$（范围外为零）。因 $F_m\ge0$，其归一化 $L^1$ 范数就是积分，即零频系数 $1/m$。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**解答。** 由下界 $\|F_m\|_4\ge (2/\pi)^2(\pi m)^{-1/4}$，而由上界 $\|F_m\|_2\le(4/(3m))^{1/2}$。所以

$$
\frac{\|F_m\|_4}{\|F_m\|_2}
\ge\frac{\sqrt3(2/\pi)^2}{2\pi^{1/4}}\,m^{1/4}.
$$

取 $m=n+1$，左侧对应次数不超过 $n$ 的三角多项式。如果存在独立于次数的常数使该比不超过 $Cn^\beta$ 且 $\beta<1/4$，让 $n\to\infty$ 即矛盾。因此指数 $1/2-1/4=1/4$ 最优。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**解答。** 若在 $t_0$ 处取等，两次基本不等式均须取等。有限和 Cauchy–Schwarz 取等要求所有 $2n+1$ 个系数的模长相等，且因多项式非零，模长为正。三角不等式取等要求 $c_ke^{ikt_0}$ 同相位。合并就是存在非零复常数 $\alpha$，使 $c_k=\alpha e^{-ikt_0}$ 对所有 $k=-n,\ldots,n$ 成立。因而且仅因而

$$
T(t)=\alpha\sum_{k=-n}^{n}e^{ik(t-t_0)}.
$$

代回可见 $\|T\|_2=|\alpha|\sqrt{2n+1}$ 且 $|T(t_0)|=(2n+1)|\alpha|$，验证充分性。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**解答。** 当 $|P(x_0)|=\|P\|_\infty=M$ 时，由 Markov 界，在交集 $[-1,1]\cap[x_0-1/(2n^2),x_0+1/(2n^2)]$ 上有 $|P|\ge M/2$。该交集的概率测度至少为 $1/(4n^2)$。故

$$
\|P\|_2^2\ge M^2/(16n^2),\qquad M\le4n\|P\|_2.
$$

对于次数均不超过 $n\ge1$ 的 $P,R$，应用于 $P-R$ 就给最大差不超过 $4n$ 倍均方根差。这里的 $4n$ 是可靠常数而非声称最小常数。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**解答。** 有 $F_2(t)=|(1+e^{it})/2|^2=(1+\cos t)/2$，故 $P_2(x)=(1+x)/2$、$Q_2(x)=(1+x)^2/4$。令 $u=(1+x)/2$，便有 $dx/2=du$，所以对整个区间的归一化范数，

$$
\|Q_2\|_1=\int_0^1u^2\,du=\frac13,\qquad
\|Q_2\|_2^2=\int_0^1u^4\,du=\frac15.
$$

第二个范数为 $1/\sqrt5$。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**解答。** 令 $a=\pi/m$。因 $p\ge1$，$4p-2>0$，从而

$$
\frac12\int_a^\infty (a/t)^{4p}t\,dt
=\frac{a^{4p}}2\frac{a^{2-4p}}{4p-2}
=\frac{a^2}{4(2p-1)}.
$$

若只用 $F_m$ 而不平方，在 $p=1$ 的角度积分中，利用相同粗上界会得到 $\frac12\int_a^\pi(a/t)^2t\,dt=(a^2/2)\log(\pi/a)$，是 $m^{-2}$ 之外还带 $\log m$ 的估计。平方核提高了尾部衰减的幂，遂能直接获得不含该项的上界。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**解答。** 当 $n$ 足够大使 $u/n^2\le2$，普通概率测度恰为 $u/(2n^2)$。Chebyshev 概率测度为

$$
\frac1\pi\arccos(1-u/n^2).
$$

设 $\theta_n=\arccos(1-u/n^2)$，则 $\theta_n\to0$ 且 $1-\cos\theta_n\sim\theta_n^2/2$，所以 $n\theta_n\to\sqrt{2u}$。第二种质量于是渐近于 $\sqrt{2u}/(\pi n)$。几何区域相同，两个概率测度下的质量却分别是 $n^{-2}$ 和 $n^{-1}$ 量级。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**解答。** 归一化测度下 $\|R-f\|_2\le\|R-f\|_\infty\le\delta$，三角不等式给 $\|P-R\|_2\le\varepsilon+\delta$。这个差是次数不超过 $n$ 的多项式，因此对于 $n\ge1$，

$$
\|P-f\|_\infty\le\|P-R\|_\infty+\|R-f\|_\infty
\le 4n(\varepsilon+\delta)+\delta.
$$

若删掉第二个假设，$P-f$ 不必是次数受控的函数。例如取 $P=0$ 及高度 $H$、支集宽度不超过 $2\varepsilon^2/H^2$ 的连续三角形尖峰 $f$，可令其平方积分范数不超过 $\varepsilon$ 而最大范数为 $H$。当 $\varepsilon>0$ 固定、$H$ 任意大时，没有由第一假设独自推出的有限最大误差界。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**解答。** 替换 $x$ 为 $-x$ 后，分母不变，括号中的差反号，外因子 $x$ 也反号，故整个函数为偶函数。对正 $x$，$|P_n(-x)|=\prod_j|x-\alpha^j|<\prod_j(x+\alpha^j)=P_n(x)$，分母严格正；在 $x=0$ 处为 $2P_n(0)>0$，并由偶性推广到负轴。$P_n$ 是首一 $n$ 次多项式，次高系数为 $\sum_j\alpha^j>0$。若 $n$ 为偶数，和式保留最高的偶次项，次数为 $n$；差式的最高奇次项是 $n-1$，乘 $x$ 后分子次数为 $n$。若 $n$ 为奇数，和式最高次数降至 $n-1$，差式保留最高奇次项 $n$，所以分子次数为 $n+1$。这里说的是所写出的分子分母的次数，约分只可能降低它们。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**解答。** 若 $0\le x\le\alpha^{n-1}$，对每个 $j$ 都有 $0\le\alpha^j-x\le\alpha^j+x$。求积得 $0\le P_n(-x)\le P_n(x)$，故分子中的差非负且不超过分母中的和。所以 $0\le r_n(x)\le x$。在 $x=\alpha^j$ 时，$P_n(-x)$ 的第 $j$ 个因子为零，而 $P_n(x)>0$，故 $r_n(\alpha^j)=\alpha^j$。由偶性，函数在负节点也精确等于绝对值。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**解答。** 令 $w=\sqrt n$，$n-1\ge w$ 当 $n\ge4$。交区间长度等于 $\min(t,w)+\min(n-1-t,w)$。若任一最小值为 $w$，总长至少为 $w$；否则总长为 $n-1\ge w$。任意长度至少 $w$ 的闭区间至少含有 $\lfloor w\rfloor$ 个整数（从左端的向上取整开始，依次取整数），交区间内的整数当然满足 $0\le j\le n-1$。又

$$
\frac{\alpha^j}{x}=\exp((t-j)/\sqrt n)\in[e^{-1},e].
$$

在这个范围内，函数 $|1-y|/(1+y)$ 的最大值在 $e^{-1}$ 或 $e$ 处取得，均为 $\beta=(e-1)/(e+1)$，因此这些因子同时具有严格的收缩。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**解答。** 改用 $t=-(\log x)/\gamma$，仍在 $x\in[\alpha^{n-1},1]$ 时有 $t\in[0,n-1]$。选所有满足 $|j-t|\le1/\gamma$ 的整数。因 $n-1\ge1/\gamma$，交区间长度至少 $1/\gamma$，故有至少 $\lfloor1/\gamma\rfloor$ 个因子满足 $\alpha^j/x=e^{\gamma(t-j)}\in[e^{-1},e]$，它们的比值模至多 $\beta$。这一区域误差至多 $2\beta^{\lfloor1/\gamma\rfloor}/(1-\beta)$。原点附近的误差则由最低节点 $e^{-(n-1)\gamma}$ 控制。两个指数的大小约为 $n\gamma$ 与 $1/\gamma$。若取 $\gamma$ 为 $n^{-1/2}$ 的常数倍，则二者都为 $\sqrt n$ 量级；过小会使最低节点不够靠近零，过大会使同一窗口内相互累乘的有效因子数太少。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**解答。** 设 $R_n(x)=Lr_n(x/L)$。在 $[-L,L]$ 中 $x/L\in[-1,1]$，故有理分母在这个区间无零点（实际上在整个实轴都无零点）。仿射伸缩及非零常数乘法不增加分子分母次数，所以它们分别至多 $n+1$ 与 $n$。且

$$
\|R_n-|x|\|_{\infty,[-L,L]}
=L\|r_n-|t|\|_{\infty,[-1,1]}\le LC e^{-c\sqrt n}.
$$

伸缩改变误差幅度，但不改变次数上的根指数尺度。

</div>

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**解答。** 对正 $x\ge\varepsilon$，误差界给 $|r(x)-x|\le\varepsilon$，且 $|r(x)+x|\ge2x-|r(x)-x|\ge x$，所以 $|S(x)|\le\varepsilon/x$。负侧 $|-x|=x$，因此 $|r(-x)-x|\le\varepsilon$、$|r(-x)+x|\ge2x-\varepsilon\ge x$。于是 $|S(-x)|=|r(-x)+x|/|r(-x)-x|\ge x/\varepsilon$。如果分母为零，后式按无穷理解；由于 $r\ne\pm x$ 恒等，相关多项式均不恒为零，零极点至多有限个。在其余点两式作比可得所需界。积分时去掉这些有限点不影响 Lebesgue 积分；在邻域内的对数奇性形如整数倍 $\log|x-x_0|$ 加有界函数，而积分区间远离零，因此是局部可积的。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**解答。** 对 $\zeta\ne0$，令 $r=|\zeta|>0$，由三角与反三角不等式得

$$
\left|\log\left|\frac{x-\zeta}{x+\zeta}\right|\right|
\le\log\frac{x+r}{|x-r|}.
$$

用 $x=rt$ 换元，尺度测度 $dx/x=dt/t$，右端的积分不依赖 $r$。再将 $(1,\infty)$ 部分用 $t=1/u$ 换成 $(0,1)$，得到两倍的 $(0,1)$ 积分。由非负幂级数展开及单调收敛，

$$
2\int_0^1\log\frac{1+t}{1-t}\frac{dt}t
=4\sum_{j=0}^\infty\frac1{(2j+1)^2}
=4(1-1/4)\frac{\pi^2}6=\frac{\pi^2}2.
$$

最后仅用 Basel 求和及去掉偶数项。若 $\zeta=0$，其对数贡献恒为零，不需要尺度换元。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**解答。** 由正项积分比较，

$$
\sum_{j\ge0}\frac1{(2j+1)^2}\le\sum_{n\ge1}n^{-2}
\le1+\int_1^\infty t^{-2}\,dt=2.
$$

于是单根对数积分至多八。分子分母总次数至多 $2(N+1)$，所以 56.3 的对数积分不超过 $16(N+1)$。与下界 $\log^2(1/\varepsilon)$ 比较得 $\varepsilon\ge e^{-4\sqrt{N+1}}$。这较 $\pi$ 的常数粗，但仍确定根指数的必要尺度。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**解答。** 写 $r=P/Q$，$\deg P\le p,\deg Q\le q$。定义 $S=(P-xQ)/(P+xQ)$，其中乘 $x$ 会把分母多项式的次数增加一，因此两个新多项式均至多 $d=\max(p,q+1)$ 次。对数积分中按重数计算的根至多 $2d$ 个。用单根界 $\pi^2/2$，有 $\log^2(1/\varepsilon)\le\pi^2 d$，故

$$
\varepsilon\ge e^{-\pi\sqrt{\max(p,q+1)}}.
$$

原来的次数和 $p+q$ 并不是分解 $S$ 后的总次数直接上界：例如 $p=0,q>0$ 时两个新多项式都可有 $q+1$ 次。应先记录乘 $x$ 和加减后的实际次数，再统计根数。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**解答。** 若两条界同时成立，必有

$$
e^{-\pi\sqrt{N+1}}\le C e^{-\eta N},
\qquad \eta N\le\log C+\pi\sqrt{N+1}.
$$

将后一式两边除以 $N$，当 $N\to\infty$ 时左边仍为正数 $\eta$，右边趋零，矛盾。若上界形如 $C'e^{-c\sqrt N}$，则比较对数后只要求 $c\sqrt N\le\log C'+\pi\sqrt{N+1}$，对于例如固定 $0<c<\pi$ 并不矛盾。所以证明排除的是比根指数尺度更大的对数误差增长，而非所有快速衰减。

</div>

## 第五十七章

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**解答。** 每个重心坐标 $x_i$ 非负，且多项系数正，因此每个权重非负（零的零次幂取一）。多项式定理给

$$
\sum_{|k|=n}\binom nk x_0^{k_0}\cdots x_d^{k_d}
=(x_0+\cdots+x_d)^n=1.
$$

节点 $k'/n$ 的各坐标非负，且 $\sum_{i=1}^d k_i/n=(n-k_0)/n\le1$，所以它们全部属于单纯形。由权重和为一以及非负性，还得到 $B_n1=1$、$\|B_nf\|_\infty\le\|f\|_\infty$。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**解答。** 对一次分类随机向量 $Y$，$Y_i$ 是概率 $x_i$ 的指示变量，所以 $\mathbb E Y_i=x_i,\mathbb E Y_i^2=x_i$；若 $i\ne j$，同一次分类不可能同时取两类，故 $\mathbb E Y_iY_j=0$。因此协方差为 $x_i(1-x_i)$ 当 $i=j$，及 $-x_ix_j$ 当 $i\ne j$。用 $n$ 次独立平均得到

$$
\operatorname{Cov}(W)=\frac{\operatorname{diag}(x)-xx^{\mathsf T}}n.
$$

其迹等于 $\mathbb E\|W-x\|_2^2=(\sum_i x_i-\|x\|_2^2)/n$，不超过 $1/n$。这同时说明不同实际坐标之间具有负的中心协方差。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**解答。** 由仿射再现与协方差公式，从 $\mathbb EW_i=x_i$ 得

$$
B_n(x_1^2)=\mathbb E W_1^2=x_1^2+\frac{x_1(1-x_1)}n,\qquad
B_n(x_1x_2)=\mathbb E W_1W_2=x_1x_2-\frac{x_1x_2}n.
$$

平方函数的偏差为非负，而混合乘积的偏差为非正。乘以 $n$ 后两种偏差分别等于 $x_1(1-x_1)$ 和 $-x_1x_2$，都是精确公式，无更高阶余项。后一个负偏差来自多项分布坐标之间的负协方差。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**解答。** 由期望表示、Hölder 条件及 $t\mapsto t^{\alpha/2}$ 的凹性，

$$
|B_nf(x)-f(x)|\le L\mathbb E\|W-x\|^\alpha
\le L(\mathbb E\|W-x\|^2)^{\alpha/2}\le L n^{-\alpha/2}.
$$

取 $x$ 的上确界即得所需一致误差界。这里的 Hölder 指数为 $0<\alpha\le1$，所用 Jensen 不等式的指数 $\alpha/2$ 属于 $(0,1)$。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**解答。** 固定实际坐标 $i$，设 $V_r=(Y_r)_i-x_i$，则 $V_r$ 独立、均值为零且 $|V_r|\le1$。展开四次幂时，凡含有某索引仅出现一次的项，其期望因独立性与零均值为零。其余项只有某索引出现四次，或者两个不同索引各出现两次，故

$$
\mathbb E\left(\sum_{r=1}^nV_r\right)^4
=\sum_r\mathbb E V_r^4+6\sum_{r<s}\mathbb E V_r^2\,\mathbb E V_s^2
\le n+3n(n-1)\le3n^2.
$$

除以 $n^4$ 得单坐标界。由 Cauchy–Schwarz，$(\sum_i |a_i|^2)^2\le d\sum_i|a_i|^4$，故 $\mathbb E\|W-x\|^4\le3d^2/n^2$。在 Taylor 余项中，对 $\|W-x\|>\delta$ 的事件，将平方距离估计为四次距离除以 $\delta^2$，乘 $n$ 后得到 $3d^2/(n\delta^2)$，从而对固定 $\delta$ 可统一趋零。

</div>

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**解答。** 对权重 $\binom nk x_0^{k_0}\cdots x_d^{k_d}$ 求 $\partial_i$，只出现 $x_i$ 与 $x_0$ 两个因子。第一类项若 $k_i\ge1$，利用 $k_i\binom nk=n\binom{n-1}{k-e_i}$，重标 $\ell=k-e_i$（此处为重心索引），得到

$$
n\sum_{|\ell|=n-1}\binom{n-1}{\ell}x^\ell f((\ell'+e_i)/n).
$$

第二类项因 $\partial_i x_0=-1$，类似重标 $\ell=k-e_0$ 得 $-n\sum_{|\ell|=n-1}\binom{n-1}{\ell}x^\ell f(\ell'/n)$。两类相加即所需导数式。若原来指数为零，该导数项直接不存在；全程没有除以 $x_i$ 或 $x_0$，所以边界也合法。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**解答。** 假设 $n\ge2$。将 58.1 的求导计算用到固定网格读数 $\Delta_i f(\ell'/n)$ 和 $n-1$ 次的权重，再求一次 $\partial_j$，得到

$$
\partial_j\partial_i B_nf=n(n-1)\sum_{|\ell|=n-2}
\binom{n-2}{\ell} x^\ell\,\Delta_j\Delta_i f(\ell'/n).
$$

明确地 $\Delta_j\Delta_i f(z)=f(z+(e_i+e_j)/n)-f(z+e_i/n)-f(z+e_j/n)+f(z)$；若 $i=j$，即通常二阶前向差。所有起点实际坐标之和不超过 $(n-2)/n$，增加的两个单位总量不超过 $2/n$，且没有负坐标，所以全部节点均仍在单纯形内。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**解答。** 写 $Z-x=(L'/n-(n-r)x/n)-rx/n+n^{-1}\sum_jt_je_{i_j}$。第一项的平方范数期望为 $(n-r)n^{-2}\operatorname{tr}(\operatorname{diag}(x)-xx^{\mathsf T})\le1/n$，所以其范数期望不超过 $1/\sqrt n$。第二项范数至多 $r/n$，第三项因 $0\le t_j\le1$ 也至多 $r/n$。合计得 $\mathbb E\|Z-x\|\le n^{-1/2}+2r/n$。记 $D=\partial^\alpha f$，定义其一致模量 $\omega_D$，用远距离事件的 Markov 界得到

$$
|\mathbb ED(Z)-D(x)|
\le\omega_D(\delta)+\frac{2\|D\|_\infty}{\delta}\left(n^{-1/2}+2r/n\right).
$$

先选小 $\delta$，再令 $n$ 大，即证明平均一致趋于 $D(x)$；下降阶乘因子趋于一，得到导数逼近。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**解答。** 六个节点中 $f(1,0)=f(0,1)=1$，$f(1/2,0)=f(0,1/2)=1/2$，另外两个为零。相应权重为 $x^2,y^2,2x(1-x-y),2y(1-x-y)$，于是 $B_2 f=x+y-2xy$。取两点 $(0,0),(1/2,1/2)$，多项式值分别为零、$1/2$；中点 $(1/4,1/4)$ 的值为 $1/2-1/8=3/8$，严格大于端点平均值 $1/4$，违反凸函数的中点不等式。原函数是绝对值与线性映射复合，确为凸函数，故反例成立。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**解答。** 由协方差公式和仿射再现，

$$
B_nf(x)=x^{\mathsf T}Ax+b^{\mathsf T}x+c+
\frac1n\operatorname{tr}\bigl(A(\operatorname{diag}(x)-xx^{\mathsf T})\bigr).
$$

因为 $\operatorname{tr}(Axx^{\mathsf T})=x^{\mathsf T}Ax$，第一项与偏差的二次项合并为 $(1-1/n)x^{\mathsf T}Ax$；其余为仿射项。因此 Hessian 为 $2(1-1/n)A$，在 $n\ge1$ 时半正定，$B_nf$ 联合凸。这个精确结论依赖二次函数在 Taylor 展开中没有高阶余项，并不适用于所有凸函数；上一题的非二次凸函数给出了联合保凸性失败的实例。

</div>

## 第五十九章

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**解答。** 当 $|\beta|=r$、$n\ge r$，有

$$
x^\beta(\sum_i x_i)^{n-r}
=\sum_{|\gamma|=n-r}\binom{n-r}{\gamma}x^{\beta+\gamma}.
$$

对 $|\alpha|=n$，若 $\alpha_i\ge\beta_i$ 对所有 $i$ 成立，则唯一相应项为 $\gamma=\alpha-\beta$。其 Bernstein 系数是普通幂系数除以 $\binom n\alpha$：

$$
\frac{\binom{n-r}{\alpha-\beta}}{\binom n\alpha}
=\frac{\prod_i\alpha_i!/(\alpha_i-\beta_i)!}{n!/(n-r)!}
=\frac{\prod_i(\alpha_i)_{\beta_i}}{(n)_r}.
$$

若有 $\alpha_i<\beta_i$，不存在相应的非负整数 $\gamma_i$，故原幂系数及 Bernstein 系数都为零。下降阶乘约定恰好自动编码了这一情形。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**解答。** 将 $n$ 个编号对象分成各有 $\alpha_i$ 个的颜色类。指定一条长 $r$ 的颜色序列，颜色 $i$ 出现 $\beta_i$ 次。以有放回独立均匀抽取求其概率为 $\prod_i(\alpha_i/n)^{\beta_i}$。条件于所有编号不同的事件 $D$，所有有序互异编号元组等可能，共 $(n)_r$ 种；符合指定颜色序列的方式数为 $\prod_i(\alpha_i)_{\beta_i}$。设 $H$ 为该颜色事件。若 $D^c$ 概率非零，由全概率公式

$$
|\mathbb P(H)-\mathbb P(H\mid D)|
=\mathbb P(D^c)|\mathbb P(H\mid D^c)-\mathbb P(H\mid D)|
\le\mathbb P(D^c);
$$

若 $\mathbb P(D^c)=0$，两概率直接相同。每一对抽取的编号相等概率为 $1/n$，并界给 $\mathbb P(D^c)\le r(r-1)/(2n)$。将上式乘以各 $|c_\beta|$ 求和即得系数误差界。当 $r=0$ 无抽取，当 $r=1$ 只有一次，均不可能发生重复编号，因此误差恰为零。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**解答。** 普通齐次展开为 $p=(5/4)x^2-(3/2)xy+(5/4)y^2$，因此 $A=5/4+3/2+5/4=4$。在 $x+y=1$ 时 $p=(x-y)^2+1/4$，故 $\mu=1/4$，且在 $x=y=1/2$ 达到最小值。次数 $r=2$，所以充分条件为 $n>A/\mu=16$，可取 $n=17$。精确系数为

$$
b^{(n)}_{k,n-k}=\frac14+\frac{(2k-n)^2-n}{n(n-1)}.
$$

当 $n=4$，取 $k=2$ 时最小值为 $1/4-1/3=-1/12<0$。当 $n=5$ 时，平方项最小为一，故全部系数至少为 $1/4-1/5=1/20>0$。因此充分次数界比较保守，并不代表必须进行到十七次升阶。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**解答。** 对 $p=x^2-2xy+y^2$，由精确升阶公式，

$$
b^{(n)}_{k,n-k}=\frac{k(k-1)-2k(n-k)+(n-k)(n-k-1)}{n(n-1)}
=\frac{(2k-n)^2-n}{n(n-1)}.
$$

若 $n$ 偶，选 $k=n/2$，得 $-1/(n-1)$；若 $n$ 奇且 $n\ge3$，选 $k=(n\pm1)/2$，得 $-1/n$。二者均为负。原函数是这些系数的非负权重平均，而非单个系数的逐点值；系数非负推出函数非负，但函数非负不必反推每个系数非负。且 $p$ 在单纯形内部有零点，并不满足 Pólya 定理的严格正假设。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**解答。** 由 Cauchy–Schwarz，$(x_0+x_1+x_2)^2\le3(x_0^2+x_1^2+x_2^2)$，故 $\mu=1/3$，在三坐标均为 $1/3$ 时取得。次数二且 $A=3$，所以充分条件 $n>9$，可取十次。直接系数式为

$$
b_\alpha^{(n)}=\frac{\sum_{i=0}^2\alpha_i(\alpha_i-1)}{n(n-1)}.
$$

各项皆非负。$n=2$ 时 $\alpha=(1,1,0)$ 使系数为零，$n=3$ 时 $\alpha=(1,1,1)$ 使系数为零，故这两次都不满足全部严格正。而当 $n=4$，三个非负整数和为四，至少有某个 $\alpha_i\ge2$，使分子严格正，所以四次即可得到严格正证书，比十分充分次数界小。

</div>

## 第六十章

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**解答。** 当 $n=2$，写 $e_i$ 为标准坐标向量，则极形式为

$$
P(v,w)=\sum_{i=0}^d\sum_{j=0}^d b_{e_i+e_j}v_iw_j.
$$

交换 $v,w$ 后令求和指标 $i,j$ 对换，由 $e_i+e_j=e_j+e_i$ 知函数不变。固定一个输入，对另一个是线性的，于重心坐标的仿射超平面上因而是仿射的。对角线值

$$
P(x,x)=\sum_i b_{2e_i}x_i^2+2\sum_{i<j}b_{e_i+e_j}x_ix_j
=p(x),
$$

与二次 Bernstein 形式一致。由于 $v,w$ 在单纯形中，$v_iw_j\ge0$ 且 $\sum_{i,j}v_iw_j=1$，所以函数值是系数的凸组合。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**解答。** 对任意局部坐标 $y$，令 $x=\sum_i y_i w_i$。在 $P(x,\ldots,x)$ 中按每个输入分别展开，得到

$$
p(x)=\sum_{i_1,\ldots,i_n}y_{i_1}\cdots y_{i_n}P(w_{i_1},\ldots,w_{i_n}).
$$

若一个编号元组的出现次数为 $\alpha$，对称性保证对应的 $P$ 值为同一个 $b^S_\alpha$，而有 $\binom n\alpha$ 个元组具有此出现次数。因此恰有 $p(x)=\sum_\alpha b_\alpha^SB_{n,\alpha}(y)$，且 $b_\alpha^S$ 为给定顶点重复次数的极形式值。若继续在某个子单纯形内细分，可以使用该子单纯形的局部 Bernstein 表示重新定义极形式，刚才相同证明给出进一步系数为该子单纯形系数的凸组合。故其最小值不会降低，最大值不会增大；对覆盖中所有单元再取全域最小和最大，仍然保留这两个单调性质。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**解答。** 固定其余输入时，可写 $P(\ldots,v,\ldots)=\sum_i a_i v_i$，其中把当前输入固定为 $e_i$ 就给 $a_i=P(\ldots,e_i,\ldots)$，因其他输入也在单纯形中，凸组合性质给 $|a_i|\le B$。于是改变这一输入造成的差不超过 $B\|v-w\|_1$。把 $b_\alpha^S$ 所对应的全部顶点输入逐个换成同一 $x\in S$，每次距离至多 $D(S)$，总差不超过 $nBD(S)$，最后的值为 $P(x,\ldots,x)=p(x)$。因此对每个单元系数及其任一局部点，

$$
p_{\min}-nBD_{\mathcal T}\le b^S_\alpha\le p_{\max}+nBD_{\mathcal T}.
$$

取全域最小和最大给其误差界。又因每个局部点的函数值是相应局部系数的凸组合，且这些单纯形覆盖原域，必有 $l_\mathcal T\le p_{\min}\le p_{\max}\le u_\mathcal T$。两方向不等式合并即证明取值区间从外部逼近。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**解答。** 在 $d=2$，重心细分每轮直径至少按上界因子 $2/3$ 缩小，故最大直径 $D_{\mathcal T_j}\le2(2/3)^j$。所有局部系数的下界为

$$
b_\alpha^S\ge p_{\min}-nBD_{\mathcal T_j}
\ge\frac14-12(2/3)^j.
$$

只需 $(2/3)^j<1/48$。取 $j=10$，有 $(2/3)^{10}=1024/59049$，$48\cdot1024=49152<59049$，故所有局部系数严格正。$j=9$ 时 $48\cdot2^9>3^9$，所以十是利用这个特定充分界能够保证严格正的最小轮数；实际可能更早就得到正系数。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**解答。** 在全局的一维重心坐标下，$e_0=(1,0)$、$e_1=(0,1)$，令中点 $w=(1/2,1/2)$。原二次系数是 $b_{20}=1,b_{11}=-1,b_{02}=1$。二次极形式为

$$
P(v,u)=v_0u_0-(v_0u_1+v_1u_0)+v_1u_1.
$$

左半区顶点为 $e_0,w$，系数依次是 $P(e_0,e_0)=1$、$P(e_0,w)=0$、$P(w,w)=0$，即 $(1,0,0)$。右半区顶点 $w,e_1$，系数为 $P(w,w)=0$、$P(w,e_1)=0$、$P(e_1,e_1)=1$，即 $(0,0,1)$。因 Bernstein 基函数非负且和为一，两块均有函数值非负。证书中的最小系数为零，真实最小值也可为零（中点的函数值正是零），所以不应把这一次认证误报为严格正。

</div>

## 第六十一章

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**解答。** 从 $L_1=(1)$，旋转因子在各步为 $-1,i,e^{i\pi/4}$。故完整八点列表为

$$
L_8=(1,-1,i,-i,\ e^{i\pi/4},-e^{i\pi/4},ie^{i\pi/4},-ie^{i\pi/4}).
$$

前四个节点的四次幂等于一，且彼此互异，正好为四次单位根，故其首一节点多项式为 $z^4-1$。后四个节点的四次幂等于负一，恰为 $z^4+1$ 的全部根，所以八点的多项式为 $(z^4-1)(z^4+1)=z^8-1$。注意列表顺序并非沿圆周单调变化，但前缀包含的集合仍具有完整的二进块结构。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**解答。** 已有完整 $M$ 个单位根，故其节点多项式是 $z^M-1$；新追加的 $r$ 个是 $\sigma_M e_j$（$0\le j<r$）。于是

$$
w_{M+r}(z)=(z^M-1)\prod_{j=0}^{r-1}(z-\sigma_M e_j)
=(z^M-1)\sigma_M^r w_r(z/\sigma_M).
$$

在 $|z|\le1$，第一因子模至多二，第二因子模至多 $\|w_r\|_D$。由于 $r<M$，下一候选 $e_r$ 是完整块中一个 $M$ 次单位根，故 $(\sigma_Me_r)^M=-1$，使第一因子等于负二。又由更小块中的 Leja 步，$|w_r(e_r)|=\|w_r\|_D$（$r=0$ 时 $w_0=1$），因此候选 $\sigma_Me_r$ 使第二因子也达到上界，乘积取到其可能的最大值。这就证明贪心性质沿递归块持续成立。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**解答。** 二进表示分别为 $5=(101)_2$、$7=(111)_2$、$8=(1000)_2$、$13=(1101)_2$。其一的个数分别为二、三、一、三，故最大模分别为四、八、二、八。若某个正整数的二进展开中有 $s$ 个一，则它至少为最低的 $s$ 位全部取一时的值

$$
n\ge1+2+\cdots+2^{s-1}=2^s-1.
$$

所以 $2^{s_2(n)}\le n+1$。当 $n=2^s-1$ 时等号达到，这也解释了为何不能用一个对所有 $n$ 都相同的常数上界代替 $n+1$。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**解答。** 前三点是 $1,-1,i$，所以

$$
w_3(z)=(z^2-1)(z-i).
$$

因子次数为二、一，来自 $3=2+1$，且因子的常数 $1,i$ 均为单位模。前五点由完整四点块和追加点 $e^{i\pi/4}$ 组成，所以

$$
w_5(z)=(z^4-1)(z-e^{i\pi/4}).
$$

因子次数为四、一，来自 $5=4+1$。一般递推分解中，旋转只把每个因子的固定常数乘上单位模的幂，并不改变其模，因此上述两个具体例子与任意前缀的因式结构吻合。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**解答。** $\sum_{k\ge0}R^{-2^k}\le\sum_{k\ge0}R^{-k-1}<\infty$。对足够大的 $k$，$u_k=R^{-2^k}\le1/2$，有 $-\log(1-u_k)\le2u_k$，所以 $\sum_k-\log(1-u_k)<\infty$，乘积 $C_R$ 严格正。外部圆上，第 $k$ 个因子模至少为 $R^{2^k}-1$，故

$$
|w_n(\zeta)|\ge R^n\prod_{k\in I}(1-R^{-2^k})\ge R^n C_R.
$$

对 $R=2$，利用 $2^k\ge k+2$ 当 $k\ge2$，有

$$
\sum_{k=0}^\infty 2^{-2^k}\le\frac12+\frac14+\sum_{k=2}^\infty2^{-(k+2)}
=\frac78.
$$

对所有有限集合的非负 $u_k\le1$，归纳得 $\prod(1-u_k)\ge1-\sum u_k$；取极限便有 $C_2\ge1/8>0$，这是一个不依赖数值截断的粗略保证。

</div>

## 第六十二章

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**解答。** 当 $z$ 不是节点时，被积函数 $f(\zeta)w_n(z)/(w_n(\zeta)(\zeta-z))$ 在 $\zeta=z$ 的留数为 $f(z)$，在各互异节点 $e_j$ 的留数为

$$
\frac{f(e_j)w_n(z)}{w_n'(e_j)(e_j-z)}
=-f(e_j)\ell_j(z).
$$

因 $f$ 在围道内部全纯，无其它奇点。由留数定理和 $I_{n-1}f=\sum_j f(e_j)\ell_j$，积分即为 $f(z)-I_{n-1}f(z)$。当 $z$ 等于插值节点时左侧为零，围道上仍有 $\zeta\ne z$ 且 $w_n(\zeta)\ne0$，故右侧因 $w_n(z)=0$ 也为零。这与从邻近非节点位置连续取极限一致。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**解答。** $R=2,M_2\le1,C_2\ge1/8$，代入一般上界得到

$$
\|f-I_{n-1}f\|_D\le16\,2^{s_2(n)}2^{-n}\le16(n+1)2^{-n}.
$$

对完整 $n=16$，$s_2(16)=1$，保留精确因子得到 $16\cdot2\cdot2^{-16}=1/2048$。若使用较粗的 $n+1$，所得上界会更大；这里利用完整块结构反映了节点多项式的真实最大模。所有误差界针对真实无噪声的插值数据。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**解答。** 对 $z_j^M=1$，有

$$
\frac{z^M-1}{z-z_j}=\sum_{k=0}^{M-1}z^k z_j^{M-1-k},
$$

除以 $M z_j^{M-1}$ 得 $\ell_j(z)=M^{-1}\sum_{k=0}^{M-1}(z/z_j)^k$。在单位圆上每个和项模为一，故 $|\ell_j|\le1$。又对于与节点角距离 $0<d_j\le\pi$，$|z-z_j|=2\sin(d_j/2)$、$|z^M-1|\le2$，故

$$
|\ell_j(z)|\le\frac1{M\sin(d_j/2)}\le\frac{\pi}{M d_j}.
$$

后一不等式来自正弦函数在 $[0,\pi/2]$ 的弦线下界。任给圆盘中一点 $z$，可以固定单位模常数 $c_j$ 使 $|\sum_j c_j\ell_j(z)|=\sum_j|\ell_j(z)|$。由多项式最大模原理，该值不超过 $\sup_{|\zeta|=1}|\sum_j c_j\ell_j(\zeta)|\le\sup_{|\zeta|=1}\sum_j|\ell_j(\zeta)|$。对 $z$ 取上确界即得结论。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**解答。** 令角距离的分桶宽度 $\Delta=2\pi/M$。对给定单位圆点，距离在 $[k\Delta,(k+1)\Delta)$ 的节点至多两个（一侧至多一个）。当 $k=0$ 总贡献不超过二；$k\ge1$，每项由 $|\ell_j|\le\pi/(M k\Delta)=1/(2k)$，总贡献至多 $1/k$。故

$$
\Lambda_M\le2+\sum_{k=1}^{M/2}\frac1k\le3+\log M.
$$

反方向，在相邻节点的中点角度 $\pi/M$，$z^M=-1$，所以每个基函数的模为 $1/(M\sin(d_j/2))$。距离 $d_j=(2k+1)\pi/M$ 每种出现两次（$0\le k<M/2$）。用 $\sin u\le u$，得

$$
\Lambda_M\ge\frac4\pi\sum_{k=0}^{M/2-1}\frac1{2k+1}
\ge\frac2\pi\sum_{k=1}^{M/2}\frac1k
\ge\frac2\pi\log(M/2+1).
$$

因此上下界均具有对数阶。具体常数未声称是最佳常数，但足以精确确定增长的量级。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**解答。** 扰动后的插值多项式与原插值之差为 $\sum_j\eta_j\ell_j(z)$。当所有 $|\eta_j|\le10^{-6}$，

$$
\|\widehat I_{31}f-I_{31}f\|_D\le10^{-6}\Lambda_{32}
\le10^{-6}(3+\log32)<6.5\cdot10^{-6}.
$$

Lebesgue 函数连续，故在紧圆盘内存在达到上确界的点 $z_*$。对 $\ell_j(z_*)\ne0$，选 $\eta_j=\varepsilon\,\overline{\ell_j(z_*)}/|\ell_j(z_*)|$，对零基函数任取预算内扰动。则各非零项 $\eta_j\ell_j(z_*)=\varepsilon|\ell_j(z_*)|$ 为非负实数，故在此点的模恰为 $\varepsilon\Lambda_{32}$。因此这个一般的噪声放大范数确实可达到（假设复数噪声的各相位可以独立选择）。

</div>

## 第六十三章

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**解答。** 三位二进反转得到

$$
j:0,1,2,3,4,5,6,7;\qquad
\operatorname{rev}_3(j):0,4,2,6,1,5,3,7.
$$

故 $e_j=\omega^{\operatorname{rev}_3(j)}$，其中 $\omega=e^{2\pi i/8}$。反向的指数为 $7,3,5,1,6,2,4,0$，恰为逐项用七减去原先指数得到的序列。因此 $e_{7-j}=\omega^{7-\operatorname{rev}_3(j)}=\omega^{-1}\overline{e_j}$。每一对索引都由同一个三位取补规则验证，而不是仅比较无序的单位根集合。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**解答。** 由反向对称性，补节点 $e_n,\ldots,e_{N-1}$ 正好是最初 $N-n$ 个节点经过等距变换 $z\mapsto\omega^{-1}\bar z$ 后的集合。从定义取各节点距离的乘积，这个变换前后最大模相同，所以 $\|v_{N-n}\|_D=\|w_{N-n}\|_D=2^{s_2(N-n)}$。因为 $N-n=(N-1)-(n-1)$ 是 $n-1$ 的 $m$ 位逐位取补，$s_2(N-n)=m-s_2(n-1)$。又对 $n>0$，从 $n$ 减一使最低的一位一变零，尾部 $v_2(n)$ 个零变一，故 $s_2(n-1)=s_2(n)-1+v_2(n)$。两式合并得所需恒等式。$N=8$ 时，$n=5,6,7$ 的 $v_2(n)$ 分别为 $0,1,0$，故联合比值为 $2,1,2$。而 $n=8$ 时补多项式为空乘积一，$\|w_8\|_D=2$，比值为 $1/4$。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**解答。** 由于前缀及补集合恰好组成全部 $N$ 次单位根，

$$
w_n'(z)v_{N-n}(z)+w_n(z)v_{N-n}'(z)=Nz^{N-1}.
$$

在 $e_j$（$j<n$）处 $w_n(e_j)=0$，所以 $|w_n'(e_j)|=N/|v_{N-n}(e_j)|\ge N/\|v_{N-n}\|_D$。补多项式在此前缀节点非零，因为全部节点互异。将这一界代入 Lagrange 基函数，对 $z\ne e_j$ 得

$$
|\ell_j^{(n)}(z)|\le
\frac{\|w_n\|_D\|v_{N-n}\|_D}{N|z-e_j|}
\le\frac2{|z-e_j|}.
$$

最后用题二的联合比值（若 $n=N$ 则该比值是 $2/N$）。这避免了直接将许多个别小的节点间距相乘。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**解答。** 若 $\deg P\le n$，则 $Q(\zeta)=\zeta^n P(1/\zeta)$ 在零点可按多项式延拓。在 $|\zeta|=1$ 时 $|Q(\zeta)|\le\|P\|_D$，故由最大模原理其整个 $D$ 内的模不超过该值。对于 $|z|\ge1$ 代入 $\zeta=1/z$，得到 $|P(z)|\le|z|^n\|P\|_D$。任取 $|z|\le1$，在以 $z$ 为中心、半径 $1/n$ 的圆（$n\ge1$）应用 Cauchy 一阶导数估计，得

$$
|P'(z)|\le n(1+1/n)^n\|P\|_D\le en\|P\|_D.
$$

在凸圆盘内沿节点 $e_j$ 与 $z$ 间的线段积分导数，$|w_n(z)/(z-e_j)|\le\|w_n'\|_D\le en\|w_n\|_D$（在节点处解释为导数连续延拓）。配合题三下界与联合比值，得到 $|\ell_j^{(n)}(z)|\le2en$。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**解答。** 对任意 $z_0\in D$ 可选单位模复数 $c_j$，使 $\sum_j|\ell_j^{(n)}(z_0)|=|\sum_jc_j\ell_j^{(n)}(z_0)|$，再用最大模原理，表明 Lebesgue 上确界只需在圆周取值。设 $z$ 在单位圆上，$d_j$ 是最短角距离。因 $|z-e_j|\ge2d_j/\pi$，题三给 $|\ell_j|\le\pi/d_j$（$d_j>0$）；题四给近节点的统一界 $2en$。取完整 $N$ 次单位根的角间距 $\Delta=2\pi/N$。每个半开桶 $[k\Delta,(k+1)\Delta)$ 至多两个节点，因为对应两个方向的长度 $\Delta$ 半开弧各至多一个单位根；若某个节点恰为对径点也不会增加到两个以上。$k=0$ 的两项由统一界各至多 $2en$，$k\ge1$ 每项至多 $\pi/(k\Delta)=N/(2k)$。所以对 $N\ge2$，

$$
\Lambda_n\le4en+N\sum_{k=1}^{N/2}k^{-1}\le4en+N(1+\log N).
$$

$n=13$ 时 $N=16$，插值数据的独立扰动 $|\eta_j|\le\varepsilon$ 对应多项式差 $\sum_j\eta_j\ell_j$，故最大模误差不超过 $\varepsilon(52e+16(1+\log16))$。

</div>

## 第六十四章

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**解答。** $m=0$ 时 $(1-u)(1+u)=1-u^2$。若结论对 $m$ 成立，乘 $1+u^{2^{m+1}}$ 后右边成为 $(1-u^{2^{m+1}})(1+u^{2^{m+1}})=1-u^{2^{m+2}}$，归纳完成。对于 $0<u<1$，令 $m\to\infty$，得到无穷乘积等于 $1/(1-u)$。利用节点多项式的二进因式分解，对 $|z|\le r$（$r>1$）有

$$
|w_n(z)|\le\prod_{k\in I}(r^{2^k}+1)\le r^n\prod_{k=0}^\infty(1+r^{-2^k})
=\frac{r^{n+1}}{r-1}.
$$

第二步因所有被补入的因子 $1+r^{-2^k}>1$，故保留全部因子只会增大乘积。这样便得到所有前缀的共同上界。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**解答。** 若 $z$ 不为节点，留数公式应用于 $f(\zeta)w_n(z)/(w_n(\zeta)(\zeta-z))$ 得出误差围道式，节点处由连续性也成立。对于 $z\in D_r$、$|\zeta|=R$，有 $|\zeta-z|\ge R-r$；题一给 $|w_n(z)|\le r^{n+1}/(r-1)$，第61章给 $|w_n(\zeta)|\ge C_RR^n$。乘上围道长度并除以 $2\pi$，所以

$$
\|f-I_{n-1}f\|_{D_r}\le
\frac{RM_Rr}{(R-r)(r-1)C_R}(r/R)^n.
$$

令 $g=f-I_{n-1}f$，任意 $z\in D$ 周围半径 $r-1$ 的圆都包含于 $D_r$。Cauchy 估计给 $|g^{(j)}(z)|\le j!(r-1)^{-j}\|g\|_{D_r}$，取上确界即得固定阶导数的误差界。对于 $j=0$，也可直接用 $D\subset D_r$。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**解答。** 由倒置多项式方法，$|P(w)|\le |w|^{n-1}\|P\|_D$ 当 $|w|\ge1$ 成立，所以在 $|w|\le1+1/n$ 的圆盘内，$|P(w)|\le(1+1/n)^{n-1}\|P\|_D\le e\|P\|_D$。对每个 $z\in D$，在它周围半径 $1/n$ 的圆用 Cauchy 第 $j$ 阶导数估计，

$$
|P^{(j)}(z)|\le j!n^j e\|P\|_D.
$$

带噪数据的插值差 $P=\sum_{k<n}\eta_k\ell_k$ 满足 $\deg P\le n-1$ 且 $\|P\|_D\le\varepsilon\Lambda_n$，因此噪声部分的导数误差不超过 $e j!n^j\varepsilon\Lambda_n$。再与题二的精确插值误差以三角不等式相加，即为完整导数误差上界。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**解答。** 首先 $\prod_{k\ge0}(1-2^{-2^k})\ge1-\sum_{k\ge0}2^{-2^k}\ge1-1/2-1/4-\sum_{k=2}^\infty 2^{-2k}=1/6$（因为 $2^k\ge2k$ 对 $k\ge2$ 成立）。代入 $R=2,r=3/2$、$M_2\le1$ 后

$$
A(r,R)\le\frac{2(3/2)}{(1/2)(1/2)(1/6)}=72.
$$

二阶导数的圆盘因子为 $2!/(r-1)^2=8$，所以精确插值误差不超过 $576(3/4)^n$。当 $n=8$ 时这是完整二进块，故 $\Lambda_8\le3+\log8$，而噪声的二阶导数部分不超过 $e\cdot2!\cdot8^2\varepsilon(3+\log8)$。总误差的一个明确上界为

$$
576(3/4)^8+128e\varepsilon(3+\log8).
$$

前项是给定全纯延拓条件下的保守估计，未必是实际函数在此次数的精确误差。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**解答。** 写 $L=\log(1/\varepsilon)>1$，$c=\log(1/q)>0$，取 $n=\lceil L/c\rceil$。则 $q^n=e^{-cn}\le e^{-L}=\varepsilon$，且 $n\le L/c+1=O(L)$。对任意前缀，$\Lambda_n=O(n(1+\log n))$，所以题三的总误差为

$$
O(q^n+\varepsilon n^j\Lambda_n)=O(\varepsilon L^{j+1}(1+\log L)).
$$

若改取最小的不小于 $n$ 的二的幂 $M$，有 $n\le M<2n$，所以 $q^M\le\varepsilon$ 且 $M=O(L)$。完整块的 $\Lambda_M=O(1+\log M)$，代入得到 $O(\varepsilon L^j(1+\log L))$。固定 $j$ 后两者均趋零，因为指数衰减 $e^{-L}$ 压过固定幂以及对数因子。这些只是对给定算法和假设成立的统一上界，没有给出对所有算法的独立下界，也没有证明最坏情形函数和噪声必能同时达到各项界，故不能称为最优的精确误差阶。

</div>

## 第六十五章

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**解答。** $r<R$ 保证 Taylor 级数在采样圆上绝对一致收敛，故

$$
a_{k,N}=\frac{1}{Nr^k}\sum_{j=0}^{N-1}\sum_{\ell\ge0} a_\ell r^\ell\omega^{j(\ell-k)}
=\sum_{\ell\ge0}a_\ell r^{\ell-k}\left(\frac1N\sum_{j=0}^{N-1}\omega^{j(\ell-k)}\right).
$$

括号的和若 $N\mid(\ell-k)$ 则为一，否则由有限几何级数为零。因为 $0\le k<N$、$\ell\ge0$，留下的指标恰为 $\ell=k+qN$（$q\ge0$），所以 $a_{k,N}=\sum_{q=0}^\infty a_{k+qN}r^{qN}$。若 $f$ 为次数不超过 $N-1$ 的多项式，则 $a_{k+qN}=0$ 对 $q\ge1$ 成立，无高频混叠。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**解答。** Cauchy 系数估计给 $|a_{k+qN}|\le M R^{-k-qN}$，代入上题并对 $q\ge1$ 求和，

$$
|a_{k,N}-a_k|\le MR^{-k}\sum_{q\ge1}(r/R)^{qN}
=MR^{-k}\frac{(r/R)^N}{1-(r/R)^N}.
$$

对带噪数据，$\widehat a_{k,N}-a_{k,N}=(Nr^k)^{-1}\sum_j\eta_j\omega^{-jk}$，由 $|\eta_j|\le\varepsilon$、$|\omega|=1$ 得其模至多 $\varepsilon r^{-k}$。取专门针对某个 $k$ 的 $\eta_j=\varepsilon\omega^{jk}$，则每项贡献同相，差就是 $\varepsilon r^{-k}$，达到此单系数的噪声上界。注意达到这个系数界的扰动未必同时达到其他系数的界。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**解答。** 对 $|z|\le s<R$，拆分

$$
f(z)-\widehat P_m(z)
=\sum_{k>m}a_kz^k+\sum_{k=0}^m(a_k-a_{k,N})z^k
+\sum_{k=0}^m(a_{k,N}-\widehat a_{k,N})z^k.
$$

第一项由 Cauchy 系数界得到 $M(s/R)^{m+1}/(1-s/R)$，第二项由上题混叠界得到 $M[(r/R)^N/(1-(r/R)^N)]\sum_{k=0}^m(s/R)^k$，第三项由噪声界得到 $\varepsilon\sum_{k=0}^m(s/r)^k$。取最大模及三角不等式，就是三项误差分解。如果 $s<r$，噪声有限和不大于 $1/(1-s/r)$，与 $m$ 无关；若 $s=r$，恰为 $m+1$；若 $s>r$，则为 $((s/r)^{m+1}-1)/(s/r-1)$，以 $m$ 为指数增长。后者说明向采样圆之外延拓更易放大高阶项的噪声。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**解答。** $a_k=3^{-k}$，由混叠式

$$
a_{k,3}=\frac{3^{-k}}{1-3^{-3}}=\frac{27}{26}3^{-k}.
$$

因此三系数依次为 $27/26,9/26,3/26$，二次多项式为 $P_2(z)=(27+9z+3z^2)/26$。通过几何和直接计算

$$
(1-z/3)P_2(z)=\frac{1-(z/3)^3}{1-1/27}.
$$

在三个单位根中任一 $z$ 处有 $z^3=1$，所以右侧为一。且这些点上 $1-z/3\ne0$，故 $P_2(z)=1/(1-z/3)=f(z)$，验证了全部节点的精确插值性质。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**解答。** 这里 $r/R=1/4$、$s/R=1/2$、$s/r=2$。Taylor 尾项为 $(1/2)^3/(1-1/2)=1/4$。混叠项为

$$
\frac{(1/4)^4}{1-(1/4)^4}\left(1+\frac12+\frac14\right)
=\frac{1}{255}\frac74=\frac7{1020}.
$$

噪声项为 $\varepsilon(1+2+4)=7\varepsilon$。所以显式总误差界为 $1/4+7/1020+7\varepsilon$。固定次数 $m=2$ 继续增加采样点数 $N>4$，混叠界中的 $(1/4)^N$ 进一步下降，而 Taylor 尾量及 $7\varepsilon$ 的确定性噪声上界均不变。这个论证不依赖噪声相互独立，也不能将最坏噪声上界替换为统计平均的误差。

</div>

## 第六十六章

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**解答。** 若函数不恒为零，$M(r),M(s),M(R)>0$。对任意整数 $a$、正整数 $b$，在去掉零点的闭环域 $r\le |z|\le R$ 上，$f(z)^b z^{-a}$ 在其邻域内全纯。最大模原理给

$$
M(s)^b s^{-a}\le\max(M(r)^b r^{-a},M(R)^b R^{-a}).
$$

取 $b$ 次根，令有理数 $a/b$ 趋近 $\lambda=(\log M(R)-\log M(r))/\log(R/r)$，由连续性，两端圆的界趋于同一值，得到 $M(s)s^{-\lambda}\le M(r)r^{-\lambda}$。整理得

$$
\log M(s)\le\log M(r)+\lambda\log(s/r)
=\theta\log M(r)+(1-\theta)\log M(R)
$$

其中 $\theta=\log(R/s)/\log(R/r)$。指数化即为结论。若 $f\equiv0$，结论立即成立。这一证明始终对普通全纯函数使用最大模原理：$f^bz^{-a}$ 即使有零点也仍全纯，没有选取复对数，因此不要求无零点。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**解答。** 若 $f,g\in\mathcal F_M$ 且 $\|f-g\|_{D_r}\le\varepsilon$，则在 $D_R$ 上 $\|f-g\|\le2M$，三圆估计直接给 $\|f-g\|_{D_s}\le(2M)^{1-\theta}\varepsilon^\theta$。为检验更高指数，令 $L=\log(M/\varepsilon)/\log(R/r)>0$、$k=\lceil L\rceil$，构造 $f_\pm=\pm M(z/R)^k$。二者在 $D_R$ 的模均不超过 $M$，而采样圆上模至多 $M(r/R)^k\le\varepsilon$，故噪声允许时二者可有相同的零数据。若算法输出 $g$，则

$$
\max\bigl(\|f_+-g\|_{D_s},\|f_--g\|_{D_s}\bigr)
\ge\tfrac12\|f_+-f_-\|_{D_s}
=M(s/R)^k.
$$

又 $k\le L+1$，所以该下界至少为 $(s/R)M(s/R)^L=(s/R) M^{1-\theta}\varepsilon^\theta$。固定 $M,r,s,R$，若提出指数严格大于 $\theta$ 的统一误差上界，其与这个必要下界之比在 $\varepsilon\to0$ 时趋零，故不可能。两函数之间的条件稳定估计同样不能统一把指数提高：它们在内圆盘的距离不超过 $2\varepsilon$，而外圆盘距离至少两倍上述下界。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**解答。** 设采样点为 $r\omega^j$，$\omega^N=1$。取

$$
h(z)=M\frac{z^N-r^N}{R^N+r^N}.
$$

在 $D_R$ 上三角不等式给 $|h|\le M$，故 $h,-h$ 都满足先验约束。由于 $(r\omega^j)^N=r^N$，两个函数在节点上的数据都恰为零，所以任意确定性恢复规则给出同一个结果 $g$。由三角不等式，它在两者之一的误差至少为 $\tfrac12\|h-(-h)\|_{D_s}=\|h\|_{D_s}$。又 $|z^N-r^N|\le s^N+r^N$ 在 $D_s$ 上成立，取 $z=s e^{i\pi/N}$ 达到等号，因此所需的下界为 $M(s^N+r^N)/(R^N+r^N)$。若恢复规则随机化，逐次输出 $g$ 的两误差之和仍至少为 $2\|h\|_{D_s}$，所以平均最坏误差也具有该下界。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

**解答。** 此时 $\alpha=1/4,\sigma=1/2,\kappa=2$，所以 $\theta=\log2/\log4=1/2$。连续三圆条件稳定性为 $\|f-g\|_{D_s}\le\sqrt{2\varepsilon}$（$M=1$）。最坏恢复误差下界的系数是 $s/R=1/2$，即至少 $\sqrt\varepsilon/2$。离散 Taylor 恢复上界的系数为

$$
C=\frac{1+(1-1/4)^{-1}}{1-1/2}+\frac2{2-1}
=2(1+4/3)+2=\frac{20}3.
$$

所以给出的配对数量级界为 $(1/2)\sqrt\varepsilon$ 与 $(20/3)\sqrt\varepsilon$，后者由特定算法获得（并非最优常数）。当 $\varepsilon=1/256=4^{-4}$，$\log(M/\varepsilon)/\log(R/r)=4$，建议 $m=4,N=m+1=5$。这些公式针对给定先验类及允许噪声的最坏情形。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

**解答。** 写 $L=\log(M/\varepsilon)/\log(1/\alpha)$，$m=\lfloor L\rfloor$、$N=m+1$，其中 $\alpha=r/R,\sigma=s/R,\kappa=s/r$。由前章三项误差式，

$$
E\le\frac M{1-\sigma}\left(\sigma^{m+1}
+\frac{\alpha^{m+1}}{1-\alpha^{m+1}}\right)
+\varepsilon\frac{\kappa^{m+1}-1}{\kappa-1}.
$$

因为 $m+1>L$、$\alpha<\sigma<1$，故 $\alpha^{m+1}\le\sigma^{m+1}\le\sigma^L=(\varepsilon/M)^\theta$，而 $1-\alpha^{m+1}\ge1-\alpha$。这将前两项控制为 $\frac{1+(1-\alpha)^{-1}}{1-\sigma}M^{1-\theta}\varepsilon^\theta$。因为 $\kappa>1$ 且 $m+1\le L+1$，有 $\kappa^{m+1}\le\kappa^{L+1}=\kappa(M/\varepsilon)^{1-\theta}$（由 $\log\kappa=(1-\theta)\log(1/\alpha)$）。最后一项至多 $\frac{\kappa}{\kappa-1}M^{1-\theta}\varepsilon^\theta$。相加便得 66.4 的上界。

连续三圆不等式假设我们已有整个内圆盘上的误差信息，给出从内向外的条件稳定性；而这里算法仅有有限个圆周采样值，并明确构造恢复多项式，同时计及有限样本混叠、Taylor 截断及噪声。它给出随 $\varepsilon$ 变化的实际有限样本数及算法，而不只是比较两个已知全纯函数。

</div>

## 第六十七章

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

固定 $|y|<a$，在以 $0,2\pi,2\pi+iy,iy$ 为顶点的矩形上积分 $f(z)e^{-ikz}$。两竖边积分互相抵消，因为该函数具有周期 $2\pi$（$k$ 为整数）。由 Cauchy 定理，实轴积分等于水平线 $y$ 上的积分。故

$$
|c_k|\le \frac1{2\pi}\int_0^{2\pi}|f(x+iy)|\,|e^{-ik(x+iy)}|dx\le M e^{ky}.
$$

若 $k>0$，令 $y\downarrow-a$；若 $k<0$，令 $y\uparrow a$；对于 $k=0$ 直接得到 $|c_0|\le M$，统一为 $|c_k|\le Me^{-a|k|}$。在较窄闭带 $b<a$ 上，$|e^{ikz}|\le e^{b|k|}$。由绝对一致收敛，Fourier 级数在实轴上给出相同系数的连续函数，唯一性与解析恒等定理说明它等于 $f$。从而尾项的范数至多

$$
\sum_{|k|>K}Me^{-(a-b)|k|}
=\frac{2M e^{-(a-b)(K+1)}}{1-e^{-(a-b)}}.
$$

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

在网格 $x_j=2\pi j/N$ 上，$\frac1N\sum_j e^{ikx_j}$ 是单位根几何和。若 $N\mid k$，每个项都为一；否则公比不是一而其 $N$ 次幂为一，故和为零。将绝对收敛 Fourier 级数代入离散平均，得到 $Q_N(f)=\sum_{\ell\in\mathbb Z}c_{\ell N}$，而积分均值是 $c_0$。由上一题，

$$
|Q_N(f)-I(f)|\le\sum_{\ell\ne0}|c_{\ell N}|\le\frac{2Me^{-aN}}{1-e^{-aN}}.
$$

取 $f_N(z)=M e^{-aN}e^{iNz}$。它在闭带 $a$ 的范数是 $M$，实轴积分为零；每个网格点的值均为 $M e^{-aN}$。故误差恰为 $M e^{-aN}$，对该函数类不存在统一的 $o(e^{-aN})$ 上界（固定 $a,M>0$，随 $N$ 增长）。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

将 Fourier 级数代入 $\widetilde c_k=N^{-1}\sum_jf(x_j)e^{-ikx_j}$，由单位根正交关系，保留且只保留频率与 $k$ 同余模 $N$ 的项，即 $\widetilde c_k=\sum_{\ell\in\mathbb Z}c_{k+\ell N}$。对 $|k|<N$，

$$
|\widetilde c_k-c_k|\le M\sum_{\ell\ne0}e^{-a|k+\ell N|}
\le 2M e^{a|k|}\sum_{\ell\ge1}e^{-a\ell N}
=\frac{2Me^{-a(N-|k|)}}{1-e^{-aN}}.
$$

若 $N=2m+1$，集合 $\{-m,\ldots,m\}$ 有 $N$ 个元素，两者之差的绝对值至多 $2m<N$。故其中各个频率代表不同的模 $N$ 类。对只含这些频率的三角多项式，每个保留频率的混叠和只有其本身的一项，离散系数等于真实系数，故恢复精确。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

当 $N=2m$，$x_j=\pi j/m$，所以 $e^{imx_j}=e^{-imx_j}=(-1)^j$。两组样本完全相同。它们的差 $2i\sin(mz)$ 是非零整函数且周期 $2\pi$，并在所有网格点取零。故零函数与它具有相同样本，或者正、负最高频率无法仅由该网格区分。如需双边对称保留频率，可避免同时保留无法辨识的最高频率，取 $|k|\le m-1$。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

由 $|\eta_j|\le\delta$，有 $|d_k-\widetilde c_k|=|N^{-1}\sum_j\eta_je^{-ikx_j}|\le\delta$。把 $f-P_K$ 展开为三部分：

$$
\sum_{|k|>K}c_ke^{ikz}+\sum_{|k|\le K}(c_k-\widetilde c_k)e^{ikz}+\sum_{|k|\le K}(\widetilde c_k-d_k)e^{ikz}.
$$

第一项由第一题的解析系数衰减得到 $2Me^{-(a-b)(K+1)}/(1-e^{-(a-b)})$。第二项使用第三题的混叠估计，再乘 $|e^{ikz}|\le e^{b|k|}$，得到 $2Me^{-aN}\sum_{|k|\le K}e^{(a+b)|k|}/(1-e^{-aN})$。第三项由每个离散系数的噪声误差不超过 $\delta$，得到 $\delta\sum_{|k|\le K}e^{b|k|}$。三角不等式加总即为所求。这三项分别来自被舍弃的真实高频、保留频率的模 $N$ 别名高频、及样本误差进入离散系数后的解析延拓放大。

</div>

## 第六十八章

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

若 $f,-f$ 都属于函数类且与允许噪声组合可产生同一数据 $y$，则任意算法的两个可能误差满足

$$
\|A(y)-f\|_b+\|A(y)+f\|_b\ge\|f-(-f)\|_b=2\|f\|_b.
$$

至少一项不小于 $\|f\|_b$，故最坏误差至少为这一值。设 $0<\delta\le M$，$k=\lceil a^{-1}\log(M/\delta)\rceil$，则 $f_k$ 的闭带 $a$ 范数为 $M$，实轴绝对值为 $M e^{-ak}\le\delta$。选择噪声分别为其样本的相反数，就能使 $f_k,-f_k$ 都产生零数据。闭带 $b$ 范数为 $M e^{-(a-b)k}$，由上取整 $k<a^{-1}\log(M/\delta)+1$，得到

$$
E_*(M,\delta,N)\ge M e^{-(a-b)k}\ge e^{-(a-b)}M^{b/a}\delta^{1-b/a}.
$$

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

对实数 $x,y$，由三角函数复变量展开，

$$
|\sin(x+iy)|^2=\sin^2 x\cosh^2 y+\cos^2 x\sinh^2 y=\sin^2 x+\sinh^2 y.
$$

因此在 $|\operatorname{Im}z|\le c$ 的闭带，$\sin(mz)$ 的范数为 $\cosh(mc)$，由实部取 $\pi/(2m)$、虚部取 $c$ 达到。故 $g_m$ 在闭带 $a$ 的范数正好 $M$，闭带 $b$ 的范数为

$$
M\frac{\cosh(mb)}{\cosh(ma)}
=M e^{-m(a-b)}\frac{1+e^{-2mb}}{1+e^{-2ma}}\ge M e^{-m(a-b)}.
$$

所有网格 $x_j=\pi j/m$ 上 $\sin(mx_j)=0$，所以 $g_m,-g_m$ 不用噪声即可产生同一零数据。上一题的不可辨识论证给出所求采样下界。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

对 $c>0, K\ge0$，

$$
\sum_{|k|\le K}e^{c|k|}\le2\sum_{k=0}^K e^{ck}
\le\frac{2e^{cK}}{1-e^{-c}}.
$$

在三项界中，第一项保持 $2Me^{-(a-b)(K+1)}/(1-e^{-(a-b)})$。第二项有 $N=2m\ge2(K+1)$，故 $1-e^{-aN}\ge1-e^{-2a}$，且 $-aN+(a+b)K\le-(a-b)K-2a\le-(a-b)(K+1)$。应用 $c=a+b$ 的几何和界后，第二项至多

$$
\frac{4M e^{-(a-b)(K+1)}}{(1-e^{-2a})(1-e^{-(a+b)})}.
$$

第三项应用 $c=b>0$ 后至多 $2\delta e^{bK}/(1-e^{-b})$。三项系数之和取为 $C_{a,b}$，即可同时控制两类型误差的系数，得到 $C_{a,b}[Me^{-(a-b)(K+1)}+\delta e^{bK}]$。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

设 $\theta=(a-b)/a$，$L=a^{-1}\log(M/\delta)\ge0$。所选 $K$ 满足 $0\le K\le m-1$ 且 $K\le L$，因而 $\delta e^{bK}\le M^{1-\theta}\delta^\theta$。若 $K=\lfloor L\rfloor$，则 $K+1>L$，第一项至多 $M e^{-(a-b)L}=M^{1-\theta}\delta^\theta$；若 $K=m-1$，第一项等于 $M e^{-m(a-b)}$。所以算法误差不超过 $2C_{a,b}\max\{M^{1-\theta}\delta^\theta,M e^{-m(a-b)}\}$，与前两题的最大下界同阶。对于 $\delta=0$，直接令 $K=m-1$ 获得误差至多 $C_{a,b}M e^{-m(a-b)}$，精确采样下界仍成立。对于 $\delta=M$，则 $L=0,K=0$，噪声量级恰为 $M$，第一项也不超过 $M$；下界中的 $f_0=M$ 本身使最坏误差至少为 $M$，输出零函数即可达到不超过 $M$。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

$a=2,b=1$ 时 $\theta=1/2$。噪声量级为 $\sqrt{M\delta}$，采样量级为 $M e^{-m}=M e^{-N/2}$。当 $0<\delta\le M$，令二者相等，

$$
M e^{-N/2}=\sqrt{M\delta}
\quad\Longleftrightarrow\quad N=\log(M/\delta).
$$

由于 $N$ 为偶数，若要让采样项不高于噪声项，应取不小于该阈值的最小正偶数。对 $\delta=M e^{-10}$，阈值为 $N=10$，此时噪声量级是 $M e^{-5}$；若增加到 $N=40$，采样项下降至 $M e^{-20}$，远低于不变的噪声项。最坏误差的主导量级仍为 $M e^{-5}$，再增加点数不能改变这个量级。

</div>

## 第六十九章

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

根据解析带 Fourier 系数估计 $|c_k|\le M e^{-a|k|}$，对任何固定整数 $r\ge0$，级数 $\sum_k(ik)^r c_k e^{ikx}$ 在实轴绝对一致收敛（$r=0$ 时零频按原 Fourier 项处理）。逐级求导可由这一一致收敛和原级数收敛性证明，所以它等于 $f^{(r)}$。故

$$
\|f^{(r)}-p_K^{(r)}\|_\infty\le2M\sum_{k=K+1}^\infty k^r e^{-ak}
\le2C_{a,r}M(K+1)^r e^{-a(K+1)},
$$

其中令 $k=K+1+j$ 并用 $K+1+j\le(K+1)(1+j)$，得到 $C_{a,r}=\sum_{j\ge0}(1+j)^r e^{-aj}$。该级数相邻项比值趋于 $e^{-a}<1$，故有限。这一上界不依赖 $f$ 的其他细节，只依赖给定的解析带范数上界。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

若 $N\ge m$，对 $F_m$ 按频率求离散平均，只有零频为 $N$ 的倍数，故 $\frac1N\sum_jF_m(x-x_j)=1$。又 $F_m\ge0$，所以 $\sigma_m^N$ 从数据的最大范数到函数一致范数的范数不超过一。于是 $N\ge2K$ 时 $\|2\sigma_{2K}^N-\sigma_K^N\|\le3$。对纯频率 $e^{i\ell x},|\ell|\le K$，离散 Fourier 系数仅当输出频率 $k$ 与 $\ell$ 模 $N$ 同余时非零。输出频带 $|k|<2K$ 以内有 $|k-\ell|\le3K-1<N$（若 $N\ge3K$），因而只有 $k=\ell$。在 $|\ell|\le K$ 的地方，平坦通带乘子 $2(1-|\ell|/(2K))-(1-|\ell|/K)_+=1$。故单个频率精确再现，对次数 $\le K$ 的整个三角多项式由线性性成立。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

对复三角多项式 $P$，在给定点 $x$ 取模一常数 $\omega$ 使 $\omega P'(x)$ 为非负实数。$\operatorname{Re}(\omega P)$ 是实三角多项式，次数不超过 $n$，一致范数不超过 $\|P\|_\infty$，而该点导数恰为 $|P'(x)|$。第7章的实 Bernstein 不等式于是给 $|P'(x)|\le n\|P\|_\infty$，对所有 $x$ 成立。迭代可得 $\|P^{(r)}\|_\infty\le n^r\|P\|_\infty$。

第二题的再现性给 $V_K^N(y)-p_K=V_K^N((f-p_K)|_{\rm grid}+\eta)$，其一致范数至多 $3(\|f-p_K\|_\infty+\delta)$。因次数不超过 $2K-1$，求导后的范数至多 $3(2K)^r(\|f-p_K\|_\infty+\delta)$。再用第一题的零阶及 $r$ 阶导数尾界，得总误差至多

$$
(6\cdot2^r C_{a,0}+2C_{a,r})M(K+1)^r e^{-a(K+1)}+3\cdot2^r\delta K^r.
$$

取 $A_{a,r}$ 为两个系数之和即得本章上界。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

给定 $0<\delta\le M$，令 $L=\log(M/\delta)/a$ 和 $k=\max(1,\lceil L\rceil)$，取 $f_k(z)=M e^{-ak}e^{ikz}$。闭带范数为 $M$，且实轴模不超过 $\delta$。所以两个可能真值 $f_k,-f_k$ 都能在允许的噪声下产生全零数据。任意算法的两个导数误差和至少为 $2\|f_k^{(r)}\|_\infty$，故最坏误差至少为 $M e^{-ak}k^r$。从 $k\le L+1$、$k\ge(1+L)/2$ 得到下界 $e^{-a}2^{-r}\delta(1+L)^r$。取 $K=\max(1,\lfloor L\rfloor)$，假设 $N\ge3K$，则 $K+1>L$、$K\le1+L$、$K+1\le2(1+L)$，因此 $M e^{-a(K+1)}\le\delta$。代入第三题上界得 $A_{a,r}(2^r+1)\delta(1+L)^r$，即与噪声下界同阶。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

当 $N=2m$，网格点 $x_j=\pi j/m$ 上 $\sin(mx_j)=0$，故 $g_m=M\sin(mz)/\cosh(ma)$ 和 $-g_m$ 在精确观测时也不可区分。它们闭带范数为 $M$。在实轴上，每次微分乘以 $m$ 并在正弦余弦之间轮换，故

$$
\|g_m^{(r)}\|_\infty=\frac{Mm^r}{\cosh(ma)}\ge Mm^r e^{-ma}.
$$

对任意导数估计算法，相同数据下两个可能的导数真值之间的距离是此范数的两倍，于是其最坏误差至少为 $Mm^r e^{-ma}$。这独立于是否存在观测噪声。

</div>

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

在多维 Fourier 积分中，每次固定其他坐标，对第 $i$ 个坐标沿周期矩形用 Cauchy 定理位移到虚部 $y_i$，两竖边因周期性抵消。重复 Fubini 及位移操作，得

$$
c_{\boldsymbol k}=(2\pi)^{-d}\int_{[0,2\pi]^d}f(x+iy)e^{-i\boldsymbol k\cdot(x+iy)}dx.
$$

取绝对值后至多为 $M e^{\sum_i k_i y_i}$。对非零 $k_i$，令 $y_i$ 朝 $-a_i\operatorname{sgn}(k_i)$ 趋近，对零频取 $y_i=0$，即得 $|c_{\boldsymbol k}|\le M e^{-\sum_i a_i|k_i|}$。该主控在 $\mathbb Z^d$ 上可和，因为总和为 $M\prod_i(1+e^{-a_i})/(1-e^{-a_i})<\infty$。所以 Fourier 级数在实环面上一致绝对收敛。其和与原函数具有同样的 Fourier 系数；由连续周期函数的 Fourier 唯一性（可依次对各坐标应用 Fejér 平均），其和就是 $f$。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

由于绝对收敛，将多维 Fourier 级数代入张量网格平均。每个频率的平均分解为各方向的单位根和，恰在每个 $N_i\mid k_i$ 时等于一，否则为零。因此

$$
Q_{\boldsymbol N}(f)=\sum_{\boldsymbol\ell\in\mathbb Z^d}c_{(\ell_1N_1,\ldots,\ell_dN_d)}.
$$

减去零频即积分均值，并由第一题，误差至多 $M\sum_{\boldsymbol\ell\ne0}\prod_i q_i^{|\ell_i|}$，其中 $q_i=e^{-a_iN_i}$。非负项的和可分解为各向几何和的乘积减去全零项，即 $M[\prod_i(1+q_i)/(1-q_i)-1]$。若网格上的观测误差 $\eta_{\boldsymbol j}$ 满足 $|\eta_{\boldsymbol j}|\le\delta$，它们的平均绝对值不超过 $\delta$，再用三角不等式就得到噪声上界。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

若 $\delta\le M$，两个常数真值 $\pm\delta$ 都在函数类中，并可通过相反噪声使数据为零，积分值差为 $2\delta$，故任意算法最坏误差至少 $\delta$。固定方向 $i$，取

$$
g_i(z)=\frac{M(1-\cos(N_i z_i))}{1+\cosh(a_iN_i)}.
$$

利用余弦在闭带的模界，其闭管状区域范数不超过 $M$，全部张量网格点有 $N_i x_i$ 为 $2\pi$ 的整数倍，故 $g_i$ 与 $-g_i$ 都产生相同零样本。其归一化积分为 $M/(1+\cosh(a_iN_i))\ge (M/2)e^{-a_iN_i}$。对相同输入数据，无论算法如何定义，只能给出一个积分估计值；它到两个相反真值的距离之和至少为真值之差的绝对值，因此最坏误差至少为正真值。选择 $a_iN_i$ 最小的方向，即得到 $(1/2)M e^{-\min_i a_iN_i}$ 的下界，与噪声下界合并得到半倍联合最大值下界。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

令 $s=\min_i a_iN_i$，则 $s^d\le\prod_i(a_iN_i)\le P\prod_i a_i=T^d$，故 $s\le T$。若放宽到实数点数，取 $N_i=T/a_i$ 恰达到等号。若 $T\ge\max_i a_i$，取 $N_i=\lfloor T/a_i\rfloor$，均为正整数，且它们的乘积不超过 $T^d/\prod_i a_i=P$。每个方向 $a_iN_i\ge T-a_i$，故 $\min_i a_iN_i\ge T-\max_i a_i$。整数取整造成的指数损失至多一个固定常数，因此结合第三题及上界给出的最坏误差量级中，它只影响常数倍。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

这里 $T=(100\cdot(1/2)\cdot2)^{1/2}=10$，可取 $N_1=20,N_2=5$，恰用 $100$ 点。两个方向的指数分别为 $a_1N_1=10,a_2N_2=10$，最小值为十。而均匀分配 $N_1=N_2=10$ 时，两个指数分别为五和二十，最小值仅为五。没有噪声时，前者的理论误差量级为 $M e^{-10}$，后者为 $M e^{-5}$，改进指数五（相应量级比为 $e^5$，常数界未优化）。若 $\delta$ 已大于两种采样方案中较大的误差尺度 $M e^{-5}$，两种算法的最坏误差都由噪声项主导，增加第一方向点数的收益不再体现在量级上；若 $\delta$ 落在 $M e^{-10}$ 和 $M e^{-5}$ 之间，则只能将主导误差改善到噪声尺度；若远小于 $M e^{-10}$，则完整指数收益得以体现。

</div>

## 第七十一章

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

在一维 $Q_\ell e_k=2^{-\ell}\sum_{j=0}^{2^\ell-1}e^{2\pi i k j/2^\ell}$。若 $2^\ell$ 整除 $k$，每项为一；否则这是首项为一、比不为一且比的 $2^\ell$ 次幂为一的等比级数，其和为零。因此 $Q_\ell e_k=\mathbf1_{\{2^\ell\mid k\}}$。特别 $Q_0e_k=1$。正层差值满足

$$
\Delta_\ell e_k=\mathbf1_{\{2^\ell\mid k\}}-\mathbf1_{\{2^{\ell-1}\mid k\}}.
$$

若 $k=0$，两指标恒为一，差为零。若 $k\ne0$，记 $j=v_2(|k|)$，则当 $1\le\ell\le j$ 两个指标均为一，当 $\ell=j+1$ 前项为零后项为一，当 $\ell>j+1$ 两项均为零。所以唯一非零正层为 $j+1$，响应负一。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

零层响应绝对值为一，故 $b_0=1+2\sum_{k\ge1}(1+k)^{-s}\le1+2\zeta(s)$。正层的非零频率是 $2^{\ell-1}$ 的非零整数倍中的一部分，由第一题每个响应绝对值为一，故

$$
b_\ell\le 2\sum_{m=1}^\infty(1+2^{\ell-1}m)^{-s}
\le 2\cdot2^{-s(\ell-1)}\sum_{m=1}^\infty m^{-s}
=2^{s+1}\zeta(s)2^{-s\ell}.
$$

取 $C_s$ 为上述零层、正层常数较大者，即有 $b_\ell\le C_s 2^{-s\ell}$。对多指标差值，逐项应用 Fourier 系数主控，

$$
\begin{aligned}
|D_{\boldsymbol\ell}f|
&\le M\sum_{\boldsymbol k}\prod_i[(1+|k_i|)^{-s}|\Delta_{\ell_i} e_{k_i}|]\\
&=M\prod_i b_{\ell_i}\le M C_s^d 2^{-s|\boldsymbol\ell|}.
\end{aligned}
$$

非负求和可按各坐标分解。再求全体非负层级和，结果至多 $M C_s^d(\sum_{\ell\ge0}2^{-s\ell})^d<\infty$，故绝对可和。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

由定义 $\sum_{\ell=0}^R\Delta_\ell=Q_R$，逐坐标张量相乘，得矩形层级和等于 $Q_R^{\otimes d}f$。此规则的 Fourier 响应对零频为一，对任何固定非零频率向量，在充分高的 $R$ 必为零，且始终在 $[0,1]$ 内。绝对可和系数允许逐项取极限，得矩形和趋于 $c_{\boldsymbol0}=I(f)$。第二题总和绝对收敛，故全体层级和有同一极限。

截去总层级大于 $L$ 的项，按总和为 $n$ 的多指标数量计数，得误差至多 $M C_s^d\sum_{n>L}\binom{n+d-1}{d-1}2^{-sn}$。令 $n=L+j$。若 $d\ge2$，用

$$
\binom{L+j+d-1}{d-1}
\le\frac{(L+j+d-1)^{d-1}}{(d-1)!}
\le\frac{(L+d)^{d-1}(j+1)^{d-1}}{(d-1)!}
$$

（$d=1$ 时两边同为一），故总误差不超过 $MK_{d,s}(L+d)^{d-1}2^{-sL}$，其中

$$
K_{d,s}=\frac{C_s^d}{(d-1)!}\sum_{j\ge1}(j+1)^{d-1}2^{-sj}
$$

为有限显式常数。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

因嵌套性，定义差层 $H_\ell=G_\ell\setminus G_{\ell-1}$（$H_0=G_0$）。若一个点在某个层级张量网格中，则其每个坐标恰属于一个不大于相应原层级的差层，所以差层总和仍不超过 $L$；反过来，所有满足这条件的差层张量都在采样集合内。它们不交，故精确点数为 $\sum_{|\boldsymbol\ell|\le L}\prod_i h_{\ell_i}$，其中 $h_0=1$、$h_\ell=2^\ell-2^{\ell-1}=2^{\ell-1}$。

直接按未去重张量网格数求和可得

$$
N_L\le\sum_{n=0}^L2^n\binom{n+d-1}{d-1}
<2^{L+1}\binom{L+d-1}{d-1}.
$$

若 $L\ge d$，仅计总层级恰为 $L$ 且各分量正的差层张量，每组点数为 $2^{L-d}$，组数为 $\binom{L-1}{d-1}$，即得下界。

对 $d=2$，$h_0,h_1,h_2,h_3$ 分别为 $1,1,2,4$。总层级为零、一、二、三的新增点数分别为

$$
1,\quad 2,\quad 2+1+2=5,\quad 4+2+2+4=12.
$$

逐层累加，故 $N_0,N_1,N_2,N_3$ 分别为 $1,3,8,20$。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

若 $k_i\ne0$，记 $j_i=v_2(|k_i|)+1$。第一题表明其非零差值仅在层级零和 $j_i$，响应分别为正一、负一。两个频率均非零时，张量非零响应只出现在 $(0,0),(j_1,0),(0,j_2),(j_1,j_2)$，依次为 $1,-1,-1,1$。若 $j_1+j_2\le L$，这四项都纳入 $A_L$，故和为零，等于真实积分。

若只有一个频率不为零，零频方向只有零层响应一，非零频方向只有上述两个响应。只要 $j_i\le L$，两项都纳入且相消；若 $j_i>L$，只有正一的零层纳入，结果为一、实际积分为零，不能精确。两个频率均为零时，恒为常数一，规则总是精确。

</div>

## 第七十二章

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

令 $L\ge d-1$ 并取正整数组合 $\boldsymbol\ell$ 的和为 $L+1$，共有 $\binom L{d-1}$ 个。频率取 $k_i=2^{\ell_i-1}$。由上一章的单频响应，多层非零项对应一个坐标子集 $S$，其中所选层为 $\ell_i$，未选层为零；响应为 $(-1)^{|S|}$。由于全部层级至少为一，每个真子集的和至多 $L$，全集和为 $L+1$，故

$$
A_L e^{i\boldsymbol k\cdot x}
=\sum_{S\subsetneq\{1,\ldots,d\}}(-1)^{|S|}
=-(-1)^d,
\qquad I(e^{i\boldsymbol k\cdot x})=0.
$$

共轭模式同样成立。构造

$$
f_L(x)=2M\sum_{\boldsymbol\ell}
\prod_i(1+2^{\ell_i-1})^{-s}\cos(\boldsymbol k(\boldsymbol\ell)\cdot x).
$$

各正向量互不相同，负向量也互不相同且不与正向量重复；展开余弦后，每个非零 Fourier 系数恰为 $M\prod_i(1+|k_i|)^{-s}$，其余系数全为零，故属于系数类。所有项在规则上的误差同号；利用 $1+2^{\ell_i-1}\le2^{\ell_i}$，每对模式的误差绝对值至少 $2M2^{-s\sum_i\ell_i}=2M2^{-s(L+1)}$。累加即得下界 $2M\binom L{d-1}2^{-s(L+1)}$。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

将每个 $\Delta_\ell$ 写成 $Q_\ell-Q_{\ell-1}$，$Q_{-1}=0$。非负张量指标 $\boldsymbol j$ 可能来自 $\boldsymbol\ell=\boldsymbol j+\boldsymbol\epsilon$，$\epsilon_i\in\{0,1\}$，该项符号为 $(-1)^{|\boldsymbol\epsilon|}$。纳入 $A_L$ 要求 $|\boldsymbol\epsilon|\le m=L-|\boldsymbol j|$。若 $m<0$ 不出现；若 $m\ge d$，系数为 $\sum_{r=0}^d(-1)^r\binom dr=(1-1)^d=0$。其余情况下以 Pascal 恒等式展开 $\binom dr=\binom{d-1}r+\binom{d-1}{r-1}$，相邻项抵消，余下 $(-1)^m\binom{d-1}m$。因此总组合式为

$$
A_L=\sum_{\max(0,L-d+1)\le|\boldsymbol j|\le L}
(-1)^{L-|\boldsymbol j|}\binom{d-1}{L-|\boldsymbol j|}Q_{\boldsymbol j}.
$$

当 $d=3,L=1$，显式式子是

$$
A_1=Q_1\otimes Q_0\otimes Q_0+
Q_0\otimes Q_1\otimes Q_0+
Q_0\otimes Q_0\otimes Q_1-2Q_0\otimes Q_0\otimes Q_0.
$$

常数响应 $3-2=1$，符合差值定义。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

每个 $Q_{\boldsymbol j}$ 是均匀正权重均值，所以其点值噪声造成的误差绝对值至多 $\delta$。总层级 $L-m$ 有 $\binom{L-m+d-1}{d-1}$ 种指标，组合式给

$$
|\widetilde A_L f-A_Lf|
\le\delta\sum_{m=0}^{\min(d-1,L)}
\binom{d-1}m\binom{L-m+d-1}{d-1}
\le\delta2^{d-1}\binom{L+d-1}{d-1}.
$$

最后使用组合数关于上端单调及二项式和。若合并权重为 $w_x$，实际误差为 $\sum_xw_x\eta(x)$，三角不等式给 $\delta\sum_x|w_x|$，选 $\eta(x)=\delta\operatorname{sgn}(w_x)$ 则达到该值（零权重处任选），故这是精确上界。

对 $d=2,L=2$，展开 $A_2$ 的五项。原点在三个正项和两个负项中的权重分别为 $1/4,1/4,1/4,-1/2,-1/2$，合为 $-1/4$。点 $(\pi,0),(0,\pi)$ 各收到两个 $1/4$ 与一个 $-1/2$，都为零。其余五个点 $(\pi/2,0),(3\pi/2,0),(0,\pi/2),(0,3\pi/2),(\pi,\pi)$ 分别只收到一个正 $1/4$。共有八个采样点，总权重为一，绝对和为 $1/4+5/4=3/2$，精确噪声放大倍数为 $3/2$。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

固定 $d,s$ 时，对充分大的 $L$，上一章两个点数界给 $N_L\asymp_d2^L(L+1)^{d-1}$。取对数，得 $1+\log N_L\asymp_d L+1$；前式也给

$$
2^{-sL}\asymp_d N_L^{-s}(L+1)^{s(d-1)}
$$

（常数还依赖固定的 $s$）。第一题下界和上一章上界给无噪声最坏误差 $\asymp_{d,s} M(L+1)^{d-1}2^{-sL}$。把两式代入，即得

$$
\sup_f |I(f)-A_Lf|
\asymp_{d,s} M N_L^{-s}(1+\log N_L)^{(s+1)(d-1)}.
$$

下界构造的是在指定规则 $A_L$ 下，各模式误差同号而积累的函数。它既没有证明这些模式在任意算法眼中数据不可辨识，也没有证明同一采样点集合上的其他权重无法改善误差。因此只能称为指定规则与所选网格规模的误差阶，不能当成一般求积算法的最优性定理。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

按建议取 $L=\lceil \frac12\log_2(2^{16})\rceil=8$。当 $d=2$，上一章差层计数给 $N_0=1$。对总和 $n\ge1$ 的层级，两个轴上的差层各有 $2^{n-1}$ 点；其余 $n-1$ 个正分量组合各有 $2^{n-2}$ 点（$n=1$ 时无此类组合）。故新增点数为 $2^n+(n-1)2^{n-2}$。归纳可验证

$$
N_L=(L+2)2^{L-1}\qquad(L\ge0);
$$

因为右侧的相邻差为 $(L+2)2^{L-1}-(L+1)2^{L-2}=(L+3)2^{L-2}$，恰等于新增点数，且 $L=0$ 取一。所以 $N_8=10\cdot128=1280$。由组合式的噪声证书 $\delta\,2^{d-1}\binom{L+d-1}{d-1}$，此时噪声上界为 $2^{-16}\cdot2\cdot9=9/32768$。

随 $L$ 增加，无噪声截断误差的指数上界最终下降，但上述噪声上界在此例中按 $L+1$ 线性增加；两者总和可能开始上升。因此单纯继续加密并非一定改善这一证书，应根据真实预算、噪声估计及需要时的合并权重进行选择。

</div>

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

沿用一维差值矩的估计，方向 $i$ 的加权 Fourier 响应满足

$$
\sum_{k\in\mathbb Z}(1+|k|)^{-s_i}|\Delta_\ell e_k|
\le C_{s_i}2^{-s_i\ell},\qquad
C_{s_i}=\max(1+2\zeta(s_i),2^{s_i+1}\zeta(s_i)).
$$

由于系数主控为各坐标乘积，张量差值对乘积 Fourier 模式的响应也乘积分解，所以

$$
|D_{\boldsymbol\ell}f|\le M\prod_i C_{s_i}2^{-s_i\ell_i}.
$$

各 $s_i>1$ 使这些层级上界之和有限（有限个几何和的乘积）。因此全体差值张量绝对可和。在各坐标层级 $R_0$ 以内的矩形和由望远镜法等于完整梯形张量。令 $R_0\to\infty$，其 Fourier 响应对任何非零模式最终为零，零模式始终为一。由原 Fourier 系数绝对可和而取极限，该张量值趋于 $I(f)$；全层级和收敛至同一值。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

对 $T\ge0$，记 $b=\lfloor T\rfloor$，令 $n=b+j,j\ge1$。组合数估计

$$
\binom{b+j+m-1}{m-1}
\le C_m(1+T)^{m-1}(1+j)^{m-1}
$$

及 $2^{-sb}\le2^s2^{-sT}$ 给出

$$
H(T)\le C_m2^s(1+T)^{m-1}2^{-sT}
\sum_{j\ge1}(1+j)^{m-1}2^{-sj}.
$$

后一个和收敛。$T<0$ 时 $H(T)$ 是全部层级和，为一有限常数，所以两情形合为 $H(T)\le C_{m,s}(1+\max(T,0))^{m-1}2^{-s\max(T,0)}$。

设高平滑方向指标为 $\boldsymbol v$，相应权重和为 $a=\sum_{i\in S}w_iv_i$。差值尾项上界可按临界方向总层级 $n$ 写为

$$
MC_{\boldsymbol s}\sum_{\boldsymbol v\ge0}2^{-\sum_{i\in S}s_iv_i}H(L-a).
$$

由于 $\max(L-a,0)\le L$，$2^{-s\max(L-a,0)}\le 2^{-sL+sa}$，可将 $(1+L)^{m-1}2^{-sL}$ 提出，剩余和为 $\sum_{\boldsymbol v}2^{-\sum_{i\in S}(s_i-sw_i)v_i}=\prod_{i\in S}(1-2^{-(s_i-sw_i)})^{-1}$。每项因 $s_i-sw_i>0$ 有限，所以得到所需 $CM(1+L)^{m-1}2^{-sL}$（常数依赖固定参数）。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

嵌套网格的最小差层为 $H_\ell=G_\ell\setminus G_{\ell-1}$（$H_0=G_0$），点数 $h_0=1,h_\ell=2^{\ell-1}$。由于所有权重正，若一个张量网格属于预算集合，每个坐标替换为不大于原层级的最小差层后仍满足预算；且所有最小差层张量不交。因此 $N_L^{\boldsymbol w}=\sum_{\boldsymbol w\cdot\boldsymbol\ell\le L}\prod_i h_{\ell_i}$。

用未去重网格规模 $2^{|\boldsymbol\ell|}$ 上界，再按高平滑指标 $\boldsymbol v$ 分组，

$$
N_L^{\boldsymbol w}\le
\sum_{\boldsymbol v:a\le L}2^{\sum_{i\in S}v_i}
\sum_{n\le\lfloor L-a\rfloor}\binom{n+m-1}{m-1}2^n .
$$

内层以最大组合数乘几何和，至多 $C_m(1+L)^{m-1}2^{L-a}$。余下 $\boldsymbol v$ 的和由全体非负指标的几何积 $\prod_{i\in S}(1-2^{-(w_i-1)})^{-1}$ 控制，故得到点数上界 $C2^L(1+L)^{m-1}$。高平滑坐标全为零层、其余分量全正且和为 $L\ge m$ 的差层张量有 $\binom{L-1}{m-1}$ 个，各有 $2^{L-m}$ 点且不重复，故下界为 $2^{L-m}\binom{L-1}{m-1}$。

点数估计中的几何积要求 $w_i-1>0$；误差估计中的几何积要求 $s_i-sw_i>0$。这就是选择 $1<w_i<s_i/s$ 的两方面原因，等号选择不能使对应几何和有限。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

取临界方向正层级 $\ell_i\ge1$ 且和为 $L+1$，设 $k_i=2^{\ell_i-1}$ 对临界方向，$k_i=0$ 对其他方向。非零频率在一维差值上只产生零层的一、指定正层的负一；零频方向只产生零层的一。因此非零张量响应对应临界方向的坐标子集。除完整临界集外的子集层级和都不超过 $L$，所以 $A_L^{\boldsymbol w}$ 的总响应为全子集交错和零减去全集符号，即 $(-1)^{m+1}$。真实积分为零。不同临界层级给不同非零正方向向量，其反向量也互不重叠。

以每个模式所允许幅值 $M\prod_{i\in R}(1+2^{\ell_i-1})^{-s}$ 配置正负方向系数，叠加为实余弦函数（每个余弦的系数是上述幅值的二倍），所有模式的误差同号。因此下界为

$$
2M\binom L{m-1}2^{-s(L+1)}
$$

因为每个 $1+2^{\ell_i-1}\le 2^{\ell_i}$，且正层级组合数为 $\binom L{m-1}$。与第二题上界合并得 $\sup_f|I-A_L^{\boldsymbol w}|\asymp M(1+L)^{m-1}2^{-sL}$。第三题给 $N_L^{\boldsymbol w}\asymp2^L(1+L)^{m-1}$，所以 $1+\log N_L^{\boldsymbol w}\asymp1+L$，且 $2^{-sL}\asymp(N_L^{\boldsymbol w})^{-s}(1+L)^{s(m-1)}$。代入得 $M(N_L^{\boldsymbol w})^{-s}(1+\log N_L^{\boldsymbol w})^{(s+1)(m-1)}$ 的正确数量阶。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

指数 $(2,3,5)$ 下，最小指数 $s=2$，仅第一个方向临界，所以 $m=1$。可选 $\boldsymbol w=(1,5/4,2)$：第二方向 $1<5/4<3/2$，第三方向 $1<2<5/2$。由第三、四题，点数 $N_L^{\boldsymbol w}\asymp2^L$，本规则最坏无噪声误差 $\asymp M2^{-2L}\asymp M(N_L^{\boldsymbol w})^{-2}$，无对数幂。

若指数变为 $(2,3,2)$，则 $s=2$ 不变，但第一、三方向均临界，故 $m=2$，可选新权重 $(1,5/4,1)$。点数改为 $\asymp2^L(1+L)$，最坏误差改为 $\asymp M(1+L)2^{-2L}$，按点数表示就是 $\asymp M(N_L^{\boldsymbol w})^{-2}(1+\log N_L^{\boldsymbol w})^3$。因此新增临界方向虽然并未改变幂次指数二，却带来了非平凡对数因子。

</div>

## 第七十四章

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

展开 $D_{\boldsymbol\ell}=\bigotimes_i(Q_{\ell_i}-Q_{\ell_i-1})$。每项选择 $\epsilon_i=0$ 或一，后者对应负号，得到网格层级 $j_i=\ell_i-\epsilon_i$。含负层级的项由 $Q_{-1}=0$ 自动消失。固定非负 $\boldsymbol j$，贡献恰来自 $\boldsymbol\ell=\boldsymbol j+\boldsymbol\epsilon$ 且 $\boldsymbol w\cdot\boldsymbol\ell\le L$，故总系数

$$
c_{\boldsymbol j}=\sum_{\boldsymbol\epsilon\in\{0,1\}^d}
(-1)^{|\boldsymbol\epsilon|}\mathbf1_{\{\boldsymbol w\cdot\boldsymbol\epsilon\le L-\boldsymbol w\cdot\boldsymbol j\}}.
$$

若 $\boldsymbol w\cdot\boldsymbol j>L$，没有任何子集纳入，所以系数为零；若 $\boldsymbol w\cdot\boldsymbol j\le L-W$（$W=\sum_iw_i$），则最大子集权重也满足条件，所有子集被纳入，系数为 $(1-1)^d=0$（$d\ge1$）。故仅当 $L-W<\boldsymbol w\cdot\boldsymbol j\le L$ 才可能非零。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

全部子集中偶数基数与奇数基数共有同样的数量，均为 $2^{d-1}$（翻转固定元素的含有状态给双射）。根据第一题，$c_{\boldsymbol j}$ 是纳入的偶数子集数减去纳入的奇数子集数，两数皆处于 $[0,2^{d-1}]$，故其绝对值至多 $2^{d-1}$。

对带内指标固定前 $d-1$ 个坐标，写 $a=\sum_{i<d}w_i j_i$。则由带范围，最后坐标须在 $( (L-W-a)/w_d,(L-a)/w_d]$ 内，是长度 $W/w_d$ 的左开右闭区间，所含整数点至多 $\lceil W/w_d\rceil$ 个。前面每坐标 $j_i$ 可取 $0,\ldots,\lfloor L/w_i\rfloor$。不必所有这些选择都可行，简单上界即

$$
|\mathcal B_L|\le \left\lceil W/w_d\right\rceil
\prod_{i<d}(\lfloor L/w_i\rfloor+1)
\le C_{\boldsymbol w,d}(1+L)^{d-1}.
$$

$d=1$ 时空乘积为一，含义仍然正确。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

每个 $Q_{\boldsymbol j}$ 是正均匀权重的平均，若每个点值误差的绝对值不超过 $\delta$，该平均误差的绝对值也不超过 $\delta$。第一、二题的组合系数与外带得

$$
|\widetilde A_L^{\boldsymbol w}f-A_L^{\boldsymbol w}f|
\le\delta\sum_{\boldsymbol j\in\mathcal B_L}|c_{\boldsymbol j}|
\le\delta 2^{d-1}|\mathcal B_L|.
$$

若实际公共点权重为 $a_x\in\mathbb R$，总误差为 $\sum_x a_x\eta(x)$，其绝对值最大可达 $\delta\sum_x|a_x|$（取 $\eta(x)=\delta\operatorname{sgn}(a_x)$），且这是三角不等式给出的上界，所以精确。

对恒一函数，所有正层差值为零，零层全张量的值为一且该层级被纳入。因此 $A_L^{\boldsymbol w}1=1$，即 $\sum_x a_x=1$。三角不等式给 $\sum_x|a_x|\ge1$；只要 $\delta>0$，最坏噪声误差至少为 $\delta$。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

对 $\boldsymbol w=(1,a)$，固定第二方向层级 $j$。所有第一方向的允许层级为 $0\le i\le\lfloor L-aj\rfloor$，而第二方向 $0\le j\le\lfloor L/a\rfloor=J$。因此

$$
A_L^{(1,a)}=\sum_{j=0}^J
\left(\sum_{i=0}^{\lfloor L-aj\rfloor}\Delta_i\right)\otimes\Delta_j
=\sum_{j=0}^J Q_{\lfloor L-aj\rfloor}\otimes\Delta_j.
$$

取 $a=2,L=3$，得 $A_3=Q_3\otimes Q_0+Q_1\otimes Q_1-Q_1\otimes Q_0$。公共网格为 $G_3\times G_0$ 与 $G_1\times G_1$ 的并。交集 $G_1\times G_0$ 两点，故总数 $8+4-2=10$。其中 $(0,0),(\pi,0)$ 同时属于三项，其权重各为 $1/8+1/4-1/2=-1/8$；$G_3\times G_0$ 上余下六点只属于第一项，权重各为 $1/8$；$G_1\times G_1$ 上的两个剩余点 $(0,\pi),(\pi,\pi)$ 权重各为 $1/4$。所以总权重 $-2/8+6/8+2/4=1$；绝对和 $2/8+6/8+2/4=3/2$，由第三题得到精确最坏噪声响应 $3\delta/2$。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

最小指数 $s=2$，仅第一方向为临界方向，所以 $m=1$。给定权重 $w_1=1$、$w_2=5/4,w_3=2$ 确保 $1<5/4<3/2=s_2/s$、$1<2<5/2=s_3/s$，满足全部条件。$M=1,\delta=2^{-20}$，保守选择

$$
L=\left\lceil\frac1s\log_2(M/\delta)\right\rceil=\lceil20/2\rceil=10.
$$

此时上一章无噪声误差证书为 $C_1(1+L)^0 2^{-2L}=C_1\delta$（临界方向仅一），本章噪声上界为 $C_2\delta(1+L)^{d-1}=121C_2\delta$。所以综合上界为 $(C_1+121C_2)2^{-20}$，若将噪声视为趋零的变量，数量级上界写作 $O(\delta(1+\log(1/\delta))^2)$。并不能因此声称实际误差一定达到这个上界。

若有固定节点预算，使用上一章差层精确计数计算每个候选整数 $L$ 的 $N_L^{\boldsymbol w}$（指标集合向下封闭且随 $L$ 非减）；只保留满足预算的层级，再按综合误差证书取最小的一层。如果已合并求积权重，可用其精确绝对和替代噪声组合上界，以免选择过于保守。

</div>

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

若 $x\in H_j$，恰从第 $j$ 层开始出现，故在 $Q_\ell$ 的权重为 $\mathbf1_{\{\ell\ge j\}}2^{-\ell}$。取相邻差，$\ell<j$ 时为零，$\ell=j$ 时为 $2^{-j}$，$\ell>j$ 时为 $2^{-\ell}-2^{-(\ell-1)}=-2^{-\ell}$。此式对 $j=0$ 也成立，因为 $Q_{-1}=0$。提取 $2^{-j}$ 后，超出最小层号 $u$ 的归一化权重 $v_u$ 在 $u=0$ 时为一，正整数 $u$ 时为 $-2^{-u}$，故

$$
V(z)=1-\sum_{u\ge1}(z/2)^u=(1-z)/(1-z/2).
$$

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

固定点最小多层号 $\boldsymbol j$，记 $q=\sum_i j_i$。只有 $\boldsymbol\ell\ge\boldsymbol j$ 的差值张量可能包含该点。设 $u_i=\ell_i-j_i$，其权重乘积为 $2^{-q}\prod_i v_{u_i}$，而截取 $\sum_i\ell_i\le L$ 等价于 $\sum_i u_i\le L-q$。因此节点权重为 $2^{-q}c_{d,L-q}$，其中 $c_{d,t}$ 是 $V(z)^d$ 的前 $t+1$ 项系数和。累计和生成函数为

$$
C_d(z)=\frac{V(z)^d}{1-z}=\frac{(1-z)^{d-1}}{(1-z/2)^d}.
$$

展开两个因子并比较 $z^t$ 系数，

$$
c_{d,t}=\sum_{k=0}^{\min(t,d-1)}(-1)^k\binom{d-1}k\binom{t-k+d-1}{d-1}2^{-(t-k)}.
$$

对固定 $d$，其中至多 $d$ 项，$\binom{t-k+d-1}{d-1}\le C_d(1+t)^{d-1}$，同时 $2^k$ 被 $2^{d-1}$ 控制，故 $|c_{d,t}|\le C'_d(1+t)^{d-1}2^{-t}$。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

一维新节点数为 $h_j=2^{j-1}$ 若 $j>0$，零层 $h_0=1$。各坐标独立计数组合，故

$$
b_{d,q}=2^{-q}\sum_{|\boldsymbol j|=q}\prod_i h_{j_i},\qquad
\sum_{q\ge0}b_{d,q}z^q=\left(1+\sum_{j\ge1}\frac{z^j}{2}\right)^d=\frac{(1-z/2)^d}{(1-z)^d}.
$$

若 $q>0$，选择恰好 $k$ 个正坐标给 $\binom dk$，正整数部分分拆 $q$ 有 $\binom{q-1}{k-1}$ 种，归一化权重 $2^{-k}$，于是

$$
b_{d,q}=\sum_{k=1}^{\min(d,q)}\binom dk2^{-k}\binom{q-1}{k-1}.
$$

当 $q\to\infty$，$k=d$ 项的次数 $d-1$、首项系数 $2^{-d}/(d-1)!$。其余项次数更低；若 $d=1$ 则只有恒定的 $1/2$ 项。故渐近 $K_dq^{d-1}$，且 $b_{d,q}\le C_d(1+q)^{d-1}$ 对所有 $q$ 成立。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

每个公共点噪声满足绝对值不超过 $\delta$，所以 $|\sum_xa(x)\eta(x)|\le\delta\sum_x|a(x)|$；取 $\eta(x)=\delta\,\operatorname{sign}a(x)$（零权重点任意）可达等号。由分层权重与计数，该系数

$$
T_{d,L}=\sum_{q=0}^L b_{d,q}|c_{d,L-q}|=\sum_{t=0}^Lb_{d,L-t}|c_{d,t}|.
$$

对固定 $t$，$b_{d,L-t}/L^{d-1}\to K_d$，所有 $L\ge1$、$t\le L$ 时统一有界。将 $t>L$ 的求和项置零后，用上一题增长界及第二题的 $\sum_t |c_{d,t}|<\infty$，可数级数的支配收敛给 $T_{d,L}/L^{d-1}\to K_d\sum_t|c_{d,t}|$。该常数正，因为 $c_{d,0}=1$。此处下界由这一个线性规则的权重构造噪声得到，不拘束权重不同、采样点不同或者非线性处理的其他算法。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

对于 $d=2$，$(1-z/2)^{-2}$ 的系数为 $(t+1)2^{-t}$，减去其乘 $z$ 的系数 $t2^{-(t-1)}$（$t=0$ 时为零）得 $c_{2,t}=(1-t)2^{-t}$。总绝对和为 $1+\sum_{t\ge2}(t-1)2^{-t}=1+1=2$，所以 $T_{2,L}/L\to (1/4)2=1/2$。对 $L=2$，最小层 $q=0$ 有一个点，权重 $c_{2,2}=-1/4$；$q=1$ 有两个点，权重 $c_{2,1}/2=0$；$q=2$ 有 $m_{2,2}=2^2(2+3)/4=5$ 个点，权重 $c_{2,0}/4=1/4$。因此权重总和 $-1/4+5/4=1$（常数精确），绝对值和 $1/4+5/4=3/2$。

</div>

## 第七十六章

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

设误差为 $E_L=\sum_xa(x)\xi_x$，每个不同点重复出现时使用同一个 $\xi_x$，其均值为零。独立性给不同点的协方差为零，故 $\mathbb EE_L=0$、$\operatorname{Var}(E_L)=\sum_xa(x)^2\operatorname{Var}(\xi_x)$。各方差相等于 $\sigma^2$ 时即为 $\sigma^2 S_{d,L}$；各方差只不超过 $\sigma^2$ 时为该值的上界。按层分解，$q$ 层有 $m_{d,q}=2^qb_{d,q}$ 个节点，每个权重平方为 $2^{-2q}c_{d,L-q}^2$，因此

$$
S_{d,L}=\sum_{q=0}^L2^{-q}b_{d,q}c_{d,L-q}^2
=2^{-L}\sum_{t=0}^L2^t b_{d,L-t}c_{d,t}^2.
$$

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

由前章的衰减界，$2^tc_{d,t}^2\le C_d(1+t)^{2d-2}2^{-t}$ 可和。固定 $t$ 时 $b_{d,L-t}/L^{d-1}\to K_d$，且所有 $L\ge1$ 时（越界置零）统一有界。所以对第一题表达式用支配收敛得 $2^LS_{d,L}/L^{d-1}\to K_d J_d$。在圆 $|z|=\sqrt2$ 上，$C_d(z)=\sum_t c_{d,t}z^t$ 绝对一致收敛，于是 Parseval 给

$$
J_d=\frac1{2\pi}\int_0^{2\pi}\left|\frac{(1-\sqrt2e^{i\theta})^{d-1}}{(1-2^{-1/2}e^{i\theta})^d}\right|^2d\theta.
$$

由于 $|1-\sqrt2 e^{i\theta}|^2=2|1-2^{-1/2}e^{i\theta}|^2$，积分为 $2^{d-1}$ 乘 $1/(2\pi)$ 下的 $|1-2^{-1/2}e^{i\theta}|^{-2}$ 积分。对后者用几何级数的 Parseval，值为 $\sum_{j\ge0}2^{-j}=2$。故 $J_d=2^d$，$K_dJ_d=1/(d-1)!$。该运算也涵盖 $d=1$，此时 $S_{1,L}=2^{-L}$ 由等权公式直接验证。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

按最小层分解得 $N_{d,L}=\sum_{q=0}^L2^qb_{d,q}=2^L\sum_{t=0}^L2^{-t}b_{d,L-t}$，因 $\sum_t2^{-t}=2$，用上题同样的支配收敛知 $N_{d,L}/(2^LL^{d-1})\to2K_d$。将此与 $S_{d,L}/(2^{-L}L^{d-1})\to1/(d-1)!$ 相乘即得

$$
N_{d,L}S_{d,L}\sim \frac{2^{1-d}}{[(d-1)!]^2}L^{2(d-1)}.
$$

若省略零权重点，实际点数 $N'_{d,L}\le N_{d,L}$；最外层 $q=L$ 权重均为 $2^{-L}c_{d,0}=2^{-L}$，故 $N'_{d,L}\ge2^Lb_{d,L}\sim K_d2^LL^{d-1}$。因此仍有 $N'_{d,L}\asymp 2^LL^{d-1}$，但完整网格的渐近常数无需等于实际非零点数的常数。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

常数精确意味着 $\sum_j a_j=1$，所以 Cauchy–Schwarz 给 $1=(\sum_j a_j)^2\le N\sum_j a_j^2$，下界为 $1/N$；等号当且仅当所有权重相同，即 $1/N$。独立同方差噪声的标准差于是至少为 $\sigma/\sqrt N$。当前稀疏规则在完整网格上，其标准差与此下界之比为 $\sqrt{N_{d,L}S_{d,L}}\sim 2^{(1-d)/2} L^{d-1}/(d-1)!$（$\sigma>0$）。这是只要求常数精确时的比较；等权规则可能不能满足目标 Fourier 混合衰减类的高精度积分偏差，因此单纯方差最优并不推出总均方风险最优。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

从第75章有一个权重 $-1/4$、五个权重 $1/4$ 及两个零权重，因此 $\sum a_x^2=6/16=3/8$；随机误差方差为 $3\sigma^2/8$。一般设偏差 $b=A_Lf-I(f)$、中心化随机误差为 $E_L$，则 $\mathbb E|b+E_L|^2=|b|^2+2\operatorname{Re}(\overline b\,\mathbb E E_L)+\mathbb E|E_L|^2=|b|^2+\sigma^2 S_{d,L}$。取平方根，用第71章 $s>1$ 的偏差界及本章方差上界，得到

$$
\sqrt{\mathbb E|\widetilde A_L f-I(f)|^2}
\le C_{d,s} M(1+L)^{d-1}2^{-sL}+C_d\sigma(1+L)^{(d-1)/2}2^{-L/2}.
$$

固定 $d,s,M,\sigma$，多项式乘指数衰减均趋零，故均方根误差趋零。此结论依赖噪声独立或不相关且中心化，并不涵盖前章对抗性同向扰动。

</div>

## 第七十七章

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

固定公共点 $x$，其最小层号为 $\boldsymbol j$。只有 $\ell_i\ge j_i$ 的张量差值可能包含它，设 $u_i=\ell_i-j_i$，一维权重为 $2^{-j_i}v_{u_i}$，因而总权重为 $2^{-|\boldsymbol j|_1}c_{\boldsymbol w,L-q}$，其中 $q=\boldsymbol w\cdot\boldsymbol j$，$c_{\boldsymbol w,t}$ 是 $\boldsymbol w\cdot\boldsymbol u\le t$ 的归一化权重和。固定加权层的生成函数是 $\prod_i V(z^{w_i})$，对系数作累计和乘 $(1-z)^{-1}$，所以

$$
C_{\boldsymbol w}(z)=\frac1{1-z}\prod_i\frac{1-z^{w_i}}{1-z^{w_i}/2}.
$$

分子至少一个 $(1-z)$ 可约去。其余可能极点位于 $|z|\ge2^{1/M}$（$M=\max_iw_i$），故对任何 $1<R<2^{1/M}$，Cauchy 系数估计给 $|c_{\boldsymbol w,t}|\le\max_{|z|=R}|C_{\boldsymbol w}(z)|R^{-t}$。因此绝对值和收敛；再选 $R>2^{1/(2M)}$，得 $2^{t/M}c_{\boldsymbol w,t}^2$ 由公比 $2^{1/M}/R^2<1$ 的几何级数主控，故其和亦有限。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

每个坐标的最小层 $j$ 有归一化计数 $2^{-j}h_j$，$j=0$ 时为一，$j\ge1$ 时为 $1/2$，将其放在加权位置 $w_i j$ 的生成函数为 $1+\frac12\sum_{j\ge1}z^{w_i j}=(1-z^{w_i}/2)/(1-z^{w_i})$。坐标相乘得

$$
B_{\boldsymbol w}(z)=\frac{\prod_i(1-z^{w_i}/2)}{\prod_i(1-z^{w_i})}.
$$

其在单位圆各零点处分子均非零（$|z^{w_i}/2|=1/2$）。每个分母因子在自身的单位根处是简单零点，因此极点的阶数等于该单位根所满足的 $z^{w_i}=1$ 的方程数。$z=1$ 全部满足，阶数为 $d$；若另一个根满足所有方程，它的有限阶须整除每个 $w_i$，也就整除最大公因子一，因此它仍只能为一。故其他极点阶数至多 $d-1$。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

在 $z=1$ 附近，因 $(1-z^{w_i})/(1-z)\to w_i$ 且分子乘积趋于 $2^{-d}$，有 $(1-z)^dB_{\boldsymbol w}(z)\to A=2^{-d}/\prod_i w_i$。所以部分分式中最高阶极点项是 $A(1-z)^{-d}$；其他项均为至多 $d-1$ 阶的单位根极点，可能另有多项式部分。对任一 $k\le d-1$，项 $(1-z/\zeta)^{-k}$ 的第 $q$ 个系数模为 $\binom{q+k-1}{k-1}=O((1+q)^{d-2})$（$d\ge2$）。故

$$
b_{\boldsymbol w,q}=A\binom{q+d-1}{d-1}+O((1+q)^{d-2})
\sim\frac{2^{-d}}{(d-1)!\prod_i w_i}q^{d-1}.
$$

全序列上亦有 $O((1+q)^{d-1})$ 上界。若 $d=1$，约去最大公因子后 $w_1=1$，有 $b_0=1,b_q=1/2$ 当 $q\ge1$，直接符合所述。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

误差绝对值至多 $\delta\sum_x|a_L^{\boldsymbol w}(x)|$，取每点噪声为 $\delta$ 乘该点权重的符号即可达到。因此系数是点权重绝对值之和；按最小加权层分组有

$$
T_{\boldsymbol w,L}=\sum_{q=0}^Lb_{\boldsymbol w,q}|c_{\boldsymbol w,L-q}|
=\sum_{t=0}^L b_{\boldsymbol w,L-t}|c_{\boldsymbol w,t}|.
$$

对固定 $t$，$b_{\boldsymbol w,L-t}/L^{d-1}\to K_{\boldsymbol w}$，且越界项按零处理后统一有界。第一题保证 $\sum_t|c_{\boldsymbol w,t}|<\infty$，故可数和的支配收敛给 $T_{\boldsymbol w,L}/L^{d-1}\to K_{\boldsymbol w}\sum_t|c_{\boldsymbol w,t}|$。常数严格正（$c_{\boldsymbol w,0}=1$），所以确实是总维数减一的增长阶；单数个方向的权重较高会改变常数，但不会消去生成函数在一的 $d$ 阶极点。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

周期权重生成函数 $C(z)=(1-z^2)/[(1-z/2)(1-z^2/2)]$。写第二个比为 $V(z^2)=\sum_jv_j z^{2j}$、第一倒数为 $\sum_{i\ge0}2^{-i}z^i$，则

$$
c_{2k}=\sum_{j=0}^k v_j2^{-2(k-j)}
=4^{-k}\left(1-\sum_{j=1}^k2^j\right)=3\cdot4^{-k}-2^{1-k}.
$$

奇数相同求和范围，故 $c_{2k+1}=c_{2k}/2$。$c_0=1$ 且后面的偶数系数均负，所以偶数绝对和为 $1+\sum_{k\ge1}(2^{1-k}-3\cdot4^{-k})=1+2-1=2$；全体绝对和为 $2(1+1/2)=3$。第三题给 $K_{(1,2)}=2^{-2}/2=1/8$，因此 $T_{(1,2),L}/L\to3/8$。

</div>

## 第七十八章

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

每个公共点独立同方差观测一次，故噪声方差为 $\sigma^2$ 乘全部合并点权重平方和。对最小多层号 $\boldsymbol j$，这样的点有 $\prod_i h_{j_i}$ 个，每点权重平方为 $2^{-2|\boldsymbol j|_1}c_{\boldsymbol w,L-\boldsymbol w\cdot\boldsymbol j}^2$，由此得

$$
S_{\boldsymbol w,L}=\sum_{\boldsymbol w\cdot\boldsymbol j\le L}\left(\prod_i 2^{-2j_i}h_{j_i}\right)c_{\boldsymbol w,L-\boldsymbol w\cdot\boldsymbol j}^2.
$$

令 $\boldsymbol u$ 为低权重坐标层级、$q$ 为最大权重的 $m$ 个坐标未加权和。加权总和为 $a(\boldsymbol u)+Mq$，且最大权重这组的计数因子按固定 $q$ 求和为 $2^{-q}b_{m,q}$。于是

$$
S_{\boldsymbol w,L}=\sum_{\boldsymbol u:a(\boldsymbol u)\le L}D(\boldsymbol u)
\sum_{q=0}^{\lfloor(L-a(\boldsymbol u))/M\rfloor}
2^{-q}b_{m,q}c_{\boldsymbol w,L-a(\boldsymbol u)-Mq}^2.
$$

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

令 $t=L-a(\boldsymbol u)-Mq$，反向条件为 $t\ge0$、$a(\boldsymbol u)+t\le L$、$a(\boldsymbol u)+t\equiv L\pmod M$，此时 $q=(L-a-t)/M$。将上一题乘以 $2^{L/M}/L^{m-1}$，因 $2^{L/M-q}=2^{(a+t)/M}$，得

$$
\frac{2^{L/M}S_{\boldsymbol w,L}}{L^{m-1}}
=\sum_{\substack{\boldsymbol u,t\\a+t\le L,\ a+t\equiv L\pmod M}}
E(\boldsymbol u)F_t\frac{b_{m,q}}{L^{m-1}},
$$

其中 $E=2^{a/M}D$、$F_t=2^{t/M}c_{\boldsymbol w,t}^2$。$E$ 的每个低权重坐标贡献为一（$u_i=0$）或 $\frac12 2^{-(1-w_i/M)u_i}$（$u_i>0$），后者公比小于一，故总和有限。$F_t$ 的可和性由第77章的指数衰减界以任意 $2^{1/(2M)}<R<2^{1/M}$ 得到，故两者乘积在全部多指标上可和。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

固定 $L\equiv r\pmod M$ 并令 $L\to\infty$。对任意固定 $(\boldsymbol u,t)$ 满足同一余数要求，它最终符合层预算，且 $q=(L-a-t)/M\sim L/M$。由第75章等权计数，$b_{m,q}/L^{m-1}\to 2^{-m}/((m-1)!M^{m-1})=K_{m,M}$。所有 $q\le L/M$，多项式上界保证比值一致有界；不满足层预算者置零。上一题的可和性给支配收敛，故极限为

$$
C_r=K_{m,M}\sum_{a(\boldsymbol u)+t\equiv r\pmod M}E(\boldsymbol u)F_t.
$$

有限性已经由同一主控保证。最大公因子一的条件使 $M$ 与所有低权重的最大公因子为一，故由 Bézout 恒等式可得整数线性组合 $\sum_{i\in J}w_i u_i\equiv r\pmod M$；将系数各加足够大的 $M$ 的倍数即可全非负且余数不变。对这一组取 $t=0$，贡献严格正，因为 $E>0$、$F_0=1$。若低权重组空，则所有权重相等且最大公因子为一，必有 $M=1$，空组及 $t=0$ 也给正项。故所有有限个余数常数严格正，从而全序列有一致的方差量级。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

$(1,2)$ 时 $M=2,m=1,K=1/2$。有 $E(0)=1$、$E(u)=2^{-u/2}/2$（$u\ge1$），因此偶数和 $1+\frac12\sum_{k\ge1}2^{-k}=3/2$，奇数和 $\frac1{2\sqrt2}\sum_{k\ge0}2^{-k}=1/\sqrt2$。第77章给 $c_{2k}=3\cdot4^{-k}-2^{1-k}$，故

$$
F_{\mathrm{even}}=\sum_{k\ge0}(9\cdot8^{-k}-12\cdot4^{-k}+4\cdot2^{-k})=\frac{72}{7}-16+8=\frac{16}{7}.
$$

$c_{2k+1}=c_{2k}/2$，所以 $F_{\mathrm{odd}}=\sqrt2 F_{\mathrm{even}}/4$。偶层常数为 $C_0=(E_{\mathrm{even}} F_{\mathrm{even}}+E_{\mathrm{odd}}F_{\mathrm{odd}})/2=2$，奇层常数为 $C_1=(E_{\mathrm{even}}F_{\mathrm{odd}}+E_{\mathrm{odd}}F_{\mathrm{even}})/2=\sqrt2$。即偶数 $L$ 时 $S_{(1,2),L}\sim2\cdot 2^{-L/2}$，奇数 $L$ 时 $S_{(1,2),L}\sim\sqrt2\cdot 2^{-L/2}$。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

当全部权重等于一，$M=1,m=d$，低权重组空且余数只有零。公式化为

$$
C_0=\frac{2^{-d}}{(d-1)!}\sum_{t\ge0}2^tc_{d,t}^2.
$$

第76章已用 Parseval 计算级数和为 $2^d$，所以 $C_0=1/(d-1)!$，即 $S_{d,L}\sim2^{-L}L^{d-1}/(d-1)!$。一般整数权重下，各余数常数有限且严格正，故同方差独立噪声的标准差与 $\sigma 2^{-L/(2M)}(1+L)^{(m-1)/2}$ 同阶（$\sigma>0$）。它在 $L$ 增大时指数趋零，而第77章确定性最坏噪声与 $\delta(1+L)^{d-1}$ 同阶；后者允许所有点噪声与权重符号完全协调取值，两模型的假设不同，不能用独立方差结论界定任意确定性误差。

</div>

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

写 $N=gN'$、$z=gz'$，则 $\gcd(N',z'_1,\ldots,z'_d)=1$。节点为 $\theta+\ell z'/N'$。若两个指标相差 $h$，两节点相同当且仅当 $N'$ 整除所有 $hz'_j$。利用 Bézout 恒等式，等价于 $N'\mid h$。因此 $\ell=0,\ldots,N'-1$ 给出全部互异节点，而其余指标每隔 $N'$ 重复，恰重复 $g$ 次。原平均化简为

$$
Q_{N,z,\theta}(f)=\frac1{N'}\sum_{\ell=0}^{N'-1}f(\theta+\ell z'/N').
$$

此式也覆盖 $N'=1$ 的退化单点情形。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

对偶条件为 $N\mid k_1$，第二坐标没有约束。故

$$
E_{\rm det}^2=
[1+2N^{-2s_1}\zeta(2s_1)][1+2\zeta(2s_2)]-1.
$$

这里减去一对应零频率。对偶中的 $(0,1)$ 具有权重一，而所有权重均至少为一，故 $E_{\rm rms}=1$。因此固定平移的确定性最坏误差不会趋零，其平方趋于 $2\zeta(2s_2)>0$；随机平移最坏误差也不趋零。例如 $f(x_1,x_2)=e^{2\pi i x_2}$ 的规则输出始终为 $e^{2\pi i\theta_2}$ 而积分为零，增加第一方向上的点数不能消除第二方向的欠采样。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

三个项的非零 Fourier 频率分别是 $\pm4,\pm8,\pm3$，只有前两组是四的倍数。函数积分为零，故固定平移误差为

$$
2\cos(8\pi\theta)+3\sin(16\pi\theta).
$$

均匀 $\Theta$ 下两项均值为零、交叉积分为零、各自平方均值乘 $1/2$，所以均方误差为 $4/2+9/2=13/2$。取 $R$ 个独立均匀平移，独立零均值误差的平均方差为 $13/(2R)$。均方根为 $\sqrt{13/(2R)}$。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

取最小权重 $w(k_*)$ 的非零对偶频率 $k_*$。实函数

$$
f(x)=\sqrt{\frac{2}{w(k_*)}}\cos(2\pi k_*\cdot x)
$$

具有两个 Fourier 系数 $\widehat f(\pm k_*)=1/\sqrt{2w(k_*)}$。因为 $w(-k_*)=w(k_*)$，范数平方为一。其积分为零，随机平移后的输出为 $\sqrt{2/w(k_*)}\cos(2\pi k_*\cdot\Theta)$，均方值正是 $1/w(k_*)$，达到上界。函数只依赖固定生成向量的对偶集合，不依赖平移抽样的具体实现，满足均方最坏误差定义中先固定输入的要求。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

记 $\overline Q$ 为 $R$ 个独立平移结果的平均。各个误差独立且零均值，故

$$
\mathbb E|\overline Q-I(f)|^2=\frac1R\sum_{k\in L^\perp\setminus\{0\}}|\widehat f(k)|^2.
$$

对任意 $\tau>0$，对非负随机变量 $|\overline Q-I(f)|^2$ 应用 Markov（即二阶 Chebyshev 界），得到

$$
\mathbb P(|\overline Q-I(f)|\ge\tau)
\le\frac{\sum_{k\in L^\perp\setminus\{0\}}|\widehat f(k)|^2}{R\tau^2}
\le\frac{E_{\rm rms}(N,z)^2\|f\|_H^2}{R\tau^2}.
$$

对于同一个平移内的不同节点，一般确实相关；不过整个一次求积误差只依赖该次平移。不同次的平移彼此独立，所以各次完整误差彼此独立，平均方差除以 $R$ 的结论不要求每个节点独立。

</div>

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

$\mathbb F_5^2$ 有 $25$ 个向量，其中 $24$ 个非零。对于模五非零频率，垂直核有五个向量，其中四个非零，因此 $q_{5,2}=4/24=1/6$。全被五整除的非零频率中最小权重是 $5^2=25$，其逆权重为 $1/25$。由随机化均方误差公式，单位球上的最坏均方平方为 $\max(1/6,1/25)=1/6$，根为 $1/\sqrt6$。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

当 $\lambda=1$ 为等式。当 $0<\lambda<1$ 且 $a,b>0$，令 $t=b/a$。函数 $(1+t)^\lambda-1-t^\lambda$ 在 $t=0$ 取零，对 $t>0$ 的导数 $\lambda[(1+t)^{\lambda-1}-t^{\lambda-1}]$ 非正，故 $(a+b)^\lambda\le a^\lambda+b^\lambda$；零项也成立。归纳得任意有限和，单调极限给无穷和，允许右侧为无穷。

将 $T_{p,\lambda}$ 乘积展开成非空子集之和，

$$
T_{p,\lambda}=\sum_{\emptyset\ne J\subset\{1,\ldots,d\}}
\left(\prod_{j\in J}A_j\right)p^{-2\lambda\sum_{j\in J}s_j}.
$$

每个子集的指数和不小于 $s_*$，故将共同上界 $p^{-2\lambda s_*}$ 提出，剩下的和正是 $S_\lambda$。结论成立。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

要求 $\lambda>1/(2s_*)=1/4$ 且 $1/(2\lambda)>7/4$，即 $\lambda<2/7$。取 $\lambda=4/15$，位于所需区间。此时 $1/(2\lambda)=15/8>7/4$，且 $2s_j\lambda\ge16/15>1$。存在生成向量使

$$
E_{\rm det}(p,z_p)\le
\left(2\left[\prod_{j=1}^d\left(1+2\zeta(8s_j/15)\right)-1\right]\right)^{15/8}p^{-15/8}.
$$

此常数对于固定指标 $s_j$ 和维数有限，且不依赖素数 $p$。没有断言其在维数趋于无穷时有统一上界。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

当 $z=(1,0)$ 时，频率 $(0,1)$ 是逆权重一的对偶频率，故均方根为一。当 $z=(1,2)$ 时，对偶条件 $k_1+2k_2\equiv0\pmod7$。权重一的非零向量满足 $k_1,k_2\in\{-1,0,1\}$；此时 $k_1+2k_2$ 介于 $-3$ 与 $3$，且只有零向量才能使其等于零。所以非零对偶频率权重大于一。乘积 $\max(1,|k_1|)\max(1,|k_2|)$ 是正整数，权重是其平方，因而至少为四。而 $(-2,1)$ 恰满足同余式且权重为四。故最坏随机平移均方根为 $1/2$，较第一向量的误差减少一半。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

设 $S_K(z)$ 为对偶非零频率中 $\|k\|_\infty\le K$ 的 $w(k)^{-1}$ 之和。所有项非负，故

$$
S_K(z)\le E_{\rm det}(p,z)^2\le S_K(z)+D_K
$$

其中 $D_K$ 为正文的公共尾界。证明尾界时，若 $\|k\|_\infty>K$，至少一个坐标 $|k_j|>K$；对每个这样的事件求和，再相加上界即可。对应坐标的和是 $2\sum_{n>K}n^{-2s_j}\le2\int_K^\infty x^{-2s_j}dx$，其余坐标的和为 $\prod_{i\ne j}(1+2\zeta(2s_i))$。逐个坐标相加即得 $D_K$。若 $S_K(z_1)-S_K(z_2)>D_K$，则

$$
E_{\rm det}(p,z_1)^2\ge S_K(z_1)>S_K(z_2)+D_K\ge E_{\rm det}(p,z_2)^2.
$$

所以第二候选严格更好。若差值小于等于尾界，这个证书未必能区分二者，可继续增大截断半径，而不能直接把近似排序当成严格排序。

</div>

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

双格点集合由同余式 $\sum_{j\le s}h_jz_j\equiv0$ 定义。将非零频率分为 $h_s=0$ 和 $h_s\ne0$：前者的最后权重 $r_s(0)=1$，且正好为前 $s-1$ 个维度的非零对偶频率，因此其和等于 $e_{s-1}^2$；后者为定义中的 $\Delta_s(z_s)$。这证明分解。在一维，$z_1\ne0\bmod p$ 可逆，所以对偶频率恰为 $h=pk$，$k\in\mathbb Z$。于是

$$
e_1^2(z_1)=2\gamma_1p^{-2s_1}\zeta(2s_1),
$$

与非零 $z_1$ 的选择无关，故可固定为一。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

对每个 $h$ 且 $h_s\ne0$，若 $p\nmid h_s$，同余式化为 $z=-h_s^{-1}\sum_{j<s}h_jz_j$，在整个域唯一，但若解为零则不在非零候选中，故概率至多 $1/(p-1)$。若 $p\mid h_s$，条件与新分量无关，只可能对所有候选成立或全部不成立，概率至多一。

由非负项的分数幂不等式，$\Delta_s^\lambda$ 可用频率权重的 $\lambda$ 次幂和控制，再以非负性交换期望求和。去掉同余限制后，$p\nmid h_s$ 的坐标和至多 $A_s$，前 $s-1$ 坐标独立求和给 $\prod_{j<s}(1+A_j)$。而对 $p\mid h_s\ne0$，写 $h_s=pk$，其和精确等于 $p^{-2s_s\lambda}A_s$。故

$$
\mathbb E_z\Delta_s(z)^\lambda
\le\left((p-1)^{-1}+p^{-2s_s\lambda}\right) A_s\prod_{j<s}(1+A_j)
\le\frac{2}{p-1}A_s\prod_{j<s}(1+A_j).
$$

最后使用 $2s_s\lambda>1$。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

选最小增量候选 $z_s$，因 $\lambda>0$，其 $\lambda$ 次幂亦最小，故不超过上一题所得平均界。由 $(u+v)^\lambda\le u^\lambda+v^\lambda$，

$$
e_s^{2\lambda}-e_{s-1}^{2\lambda}\le\Delta_s(z_s)^\lambda
\le\frac2{p-1} A_s\prod_{j<s}(1+A_j).
$$

从 $s=1$ 起累加（$e_0=0$），右侧之和中每项可写成

$$
A_s\prod_{j<s}(1+A_j)=\prod_{j\le s}(1+A_j)-\prod_{j<s}(1+A_j),
$$

因此总和等于 $\prod_{j=1}^d(1+A_j)-1$。得到

$$
e_d\le\left(\frac{2}{p-1}\left[\prod_{j=1}^d(1+A_j)-1\right]\right)^{1/(2\lambda)}.
$$

逐分量选择恰是正文算法，证明适用于其每步任意选择的最小项集合。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

取 $\lambda=1/3$，满足 $1/4<\lambda\le1$，且 $1/(2\lambda)=3/2$。此时 $A_j=2j^{-4/3}\zeta(4/3)$，因此

$$
\sum_{j\ge1}A_j=2\zeta(4/3)^2,\qquad
\prod_{j=1}^d(1+A_j)\le \exp(2\zeta(4/3)^2).
$$

故

$$
e_d\le \left(2[\exp(2\zeta(4/3)^2)-1]\right)^{3/2}(p-1)^{-3/2}.
$$

对 $p\ge2$，$p-1\ge p/2$，将常数再乘 $2^{3/2}$，即为维数无关的 $O(p^{-3/2})$ 界。此常数保守，但与维数和节点数无关。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

所给容差有 $\eta_s^\lambda=C^\lambda p^{-1}s^{-2}$，故

$$
\sum_{s=1}^d\eta_s^\lambda
\le C^\lambda p^{-1}\sum_{s=1}^\infty s^{-2}
=C^\lambda\zeta(2)p^{-1}.
$$

于是

$$
e_d^{2\lambda}\le
\frac2{p-1}\left[\prod_{j=1}^d(1+A_j)-1\right]
+C^\lambda\zeta(2)p^{-1}.
$$

两项均保留 $p^{-1}$ 的幂次，开 $2\lambda$ 次方给所求误差率。如果原权重满足维数无关条件，乘积项也有统一界，新增预算亦不随维数增长，因此整体常数维数无关。若原权重不满足该条件，容差本身虽然统一，也不能单凭它推出维数无关的整体误差常数。

</div>

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

对每个 $\ell$，绝对收敛允许写出

$$
\prod_{j=1}^s\phi_j(\ell z_j/p)=\sum_{h\in\mathbb Z^s}\left(\prod_jr_j(h_j)\right)e^{2\pi i \ell h\cdot z/p}.
$$

再平均 $\ell=0,\ldots,p-1$，有限根单位正交性使同余成立的项保留，其他项消失。因零频率的乘积权重为一，结果等于 $1+e_s^2$。保持前 $s-1$ 个分量不变时，它们的平均核乘积等于 $1+e_{s-1}^2$；从新维度的公式减去旧公式，有

$$
e_s^2-e_{s-1}^2=\frac1p\sum_{\ell=0}^{p-1}v_\ell[\phi_s(\ell z/p)-1]=\Delta_s(z).
$$

此证法不需直接遍历无限对偶频率。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

$3$ 的幂模七依次为 $1,3,2,6,4,5$，之后回到一，因此确为原根。按指数 $a=0,\ldots,5$ 排列，

$$
(V_0,\ldots,V_5)=(v_1,v_3,v_2,v_6,v_4,v_5).
$$

对应的 $U_a$ 也是依 $1,3,2,6,4,5$ 的核值减一。$b=2$ 时，实际候选为 $g^2\bmod7=2$，相关项为

$$
C_2=V_0U_2+V_1U_3+V_2U_4+V_3U_5+V_4U_0+V_5U_1.
$$

例如 $\ell=3$ 的指数 $a=1$，乘候选二得 $\ell z=6\bmod7$，正对应 $a+b=3$ 的核值；所有其他项也遵循这一规则。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

令 $C_b=\sum_{a=0}^{L-1}V_aU_{(a+b)\bmod L}$。由有限和换序和 $u=(a+b)\bmod L$，

$$
\begin{aligned}
\widehat C_k
&=\sum_a V_a\sum_b U_{(a+b)\bmod L}e^{-2\pi i kb/L}\\
&=\left(\sum_u U_u e^{-2\pi i ku/L}\right)
\left(\sum_a V_ae^{2\pi i ka/L}\right)
=\widehat U_k\widehat V_{(-k)\bmod L}.
\end{aligned}
$$

另令 $W_a=V_{(-a)\bmod L}$，则 $C_b=\sum_a W_aU_{(b-a)\bmod L}$，即循环卷积。把 $W,U$ 补零至长度 $N$，其中 $N$ 为不小于 $2L-1$ 的最小二的幂，通过长度 $N$ 的 FFT 算线性卷积（没有循环混叠）。线性卷积非零段长度至多 $2L-1$，将其中下标 $b+L$ 的项加回 $b$ 即得到长度 $L$ 的循环卷积。由于 $N<4L$，算术成本为 $O(L\log L)$。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

把两个乘积相减，按坐标逐次替换：

$$
\prod_{j=1}^s\phi_j-\prod_{j=1}^s\widetilde\phi_j
=\sum_{j=1}^s(\phi_j-\widetilde\phi_j)
\left(\prod_{i<j}\widetilde\phi_i\right)\left(\prod_{i>j}\phi_i\right).
$$

所以绝对值不超过 $\sum_j\delta_j\prod_{i\ne j}M_i=D_s$。格点平均不增加统一绝对误差。记候选的真实值 $f_z$、报告值 $\widehat f_z$，若 $|\widehat f_z-f_z|\le D$，选 $\hat z$ 最小报告值、$z_*$ 最小真实值，则

$$
f_{\hat z}\le\widehat f_{\hat z}+D\le\widehat f_{z_*}+D\le f_{z_*}+2D.
$$

所以近似选择容差至多 $2D$。若 $\widehat f_{z_1}-\widehat f_{z_2}>2D$，则 $f_{z_1}\ge\widehat f_{z_1}-D>\widehat f_{z_2}+D\ge f_{z_2}$，严格正确比较；若差值未超过两倍误差界，该证书可能无法判定排序。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

当 $s_j=1,\gamma_j=1$、截断 $K_j=K$，有 $\delta_1=\delta_2=2/K$，且 $M_1=M_2=1+2\zeta(2)=1+\pi^2/3$。因此

$$
D_2=\delta_1M_2+\delta_2M_1
=\frac4K(1+\pi^2/3).
$$

要使 $2D_2\le\eta$，可取

$$
K=\max\left(1,\left\lceil\frac{8(1+\pi^2/3)}{\eta}\right\rceil\right).
$$

这是忽略舍入误差时的充分截断长度；若数值求值另外有认证误差 $R_2>0$，则实际选择容差应使用 $2(D_2+R_2)$，而不是仅截断界。

</div>

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

由非负项的分数幂次可加性，

$$
e(p,Z)^{2\lambda}
\le\sum_{h\ne0}R(h)^\lambda\mathbf1_{\{h\cdot Z=0\bmod p\}}.
$$

对全被 $p$ 整除的非零频率，按其非零坐标子集展开乘积和，每一项至少有一个因子 $p^{-2s_j\lambda}$，因此总和至多 $p^{-2s_*\lambda}S_\lambda$。其余频率上碰撞概率为 $(p^{d-1}-1)/(p^d-1)\le1/p$，由非零线性泛函核的大小得到。于是取期望给

$$
\mathbb E e(p,Z)^{2\lambda}\le(p^{-2s_*\lambda}+p^{-1})S_\lambda\le2S_\lambda/p.
$$

这里 $2s_*\lambda>1$。由 Markov，

$$
\mathbb P(e(p,Z)^{2\lambda}>4S_\lambda/p)\le1/2,
$$

故好向量集合至少占全部非零向量的一半。这个结论只使用全空间平均，并未假设有一个已构造的特定生成向量。

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

设所条件化的子集为 $B$、事件为 $A$。若 $\mathbb P(B)\ge1/2$，则

$$
\mathbb P(A\mid B)=\frac{\mathbb P(A\cap B)}{\mathbb P(B)}
\le2\mathbb P(A)=2a.
$$

这实际上对任意概率空间成立，有限均匀集合只是此处的应用。对于固定素数 $p$ 及模 $p$ 非零的频率向量 $h$，非零生成向量均匀情况下碰撞事件概率 $(p^{d-1}-1)/(p^d-1)\le1/p$。取 $B=\mathcal G_p$，条件化后概率至多 $2/p$。若 $h$ 的所有坐标均被 $p$ 整除，则碰撞概率原本为一，无论条件化与否均为一，因此需另外处理这类频率。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

若 $H$ 有 $k$ 个不同素数因子 $p_1,\ldots,p_k$ 均处于 $(n/2,n]$，则它们的积整除 $H$，所以 $(n/2)^k\le H$，对 $n>2$ 取对数可得 $k\le\log H/\log(n/2)$（当 $H=1$，$k=0$）。对频率 $h$，取模最大的非零坐标，其模为整数 $H$，任何整除 $h$ 所有坐标的素数都必整除该整数。于是随机素数落在全整除集合中的概率至多

$$
\frac{\log H}{|\mathcal P_n|\log(n/2)}.
$$

由素数定理下界 $|\mathcal P_n|\ge c_0n/\log n$，充分大 $n$ 时这至多 $C\log H/n$。其余素数在好向量条件下的碰撞概率至多 $2/p\le4/n$。总碰撞概率因而至多 $C'(1+\log H)/n$，同时平凡上界为一。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

若 $H\le n^2$，碰撞概率至多 $C(1+\log n)/n$。只要概率非零，某个好向量对偶集合包含此频率，故 $R(h)\le(8S_\lambda)^{1/\lambda}n^{-2r}$，相乘给 $C'(1+\log n)n^{-2r-1}$。若 $H>n^2$，由 $\gamma_j\le1$ 和 $s_j\ge s_*$ 得 $R(h)\le H^{-2s_*}<n^{-4s_*}$。由于 $r<s_*$ 且 $s_*>1/2$，

$$
4s_*-(2r+1)>2s_*-1>0,
$$

所以 $n^{-4s_*}\le n^{-2r-1}$。概率至多一，故高频同样受所需的上界控制。最后取所有非零频率的上确界并开平方，得 $C''n^{-r-1/2}\sqrt{1+\log n}$。在允许的 $\lambda$ 趋近 $1/(2s_*)$ 时，幂指数可任意接近 $s_*+1/2$。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

取 $\lambda=1/3$，满足 $1/4<1/3\le1$，从而 $r=1/(2\lambda)=3/2$，随机化误差幂指数为 $r+1/2=2$。且 $\sum_{j\ge1}\gamma_j^\lambda=\sum_j j^{-4/3}=\zeta(4/3)<\infty$，所以 $S_\lambda\le\exp(2\zeta(4/3)^2)-1$ 不随维数增长。故所求界为 $C n^{-2}\sqrt{1+\log n}$，常数维数无关。证明中的生成向量分布是全部好向量集合上的均匀分布，只用该集合至少占一半及其内的确定性误差阈值；不需要先运行逐分量构造，也没有证明可以快速精确地均匀抽取这个集合。后者属于另外的算法实现问题。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

每个缩放 bump 的第 $k$ 阶导数为 $m^k\psi^{(k)}(mx-j)$ 在自身单元内的函数（其外零）。由于支撑不交，积分平方后没有交叉项，换元得到

$$
\|f_\epsilon^{(k)}\|_2^2=A_m^2 m^{2k-1}\|\psi^{(k)}\|_2^2\sum_j|\epsilon_j|^2
\le A_m^2 m^{2k}\|\psi^{(k)}\|_2^2.
$$

整数 $k\ge1$ 的范数由零频项和导数的 Fourier 权重组成，故

$$
\|f_\epsilon\|_k^2
\le\|f_\epsilon\|_2^2+(2\pi)^{-2k}\|f_\epsilon^{(k)}\|_2^2
\le C_kA_m^2m^{2k}.
$$

$k=0$ 由第一式直接得。对 $s=k+\theta$，$0<\theta<1$，将第 $h$ 项写为

$$
[\max(1,|h|)^{2k}|\widehat f(h)|^2]^{1-\theta}
[\max(1,|h|)^{2(k+1)}|\widehat f(h)|^2]^\theta.
$$

对和应用指数 $1/(1-\theta),1/\theta$ 的 Hölder，再代入整数界得到 $\|f_\epsilon\|_s^2\le C_s^2 A_m^2m^{2s}$，常数与 $m$ 及具体符号无关。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

在零函数上运行算法，至多访问 $n$ 个单元，故 $m=3n$ 时至少 $2n$ 个单元未被访问。选未访问单元的系数为一，访问的取零，构造 $f$ 与 $-f$。因为未访问单元的 bump 在所有记录采样点处均为零，自适应算法的每步观察与在零函数上一致（逐步归纳），故停止时输出相同。两函数积分之差为 $2I(f)$，其中

$$
I(f)=\frac{A_m b}m\#\{\text{未访问单元}\}\ge\frac23 A_m b.
$$

至少一个实际误差不小于 $I(f)\ge (2b/(3 C_s))(3n)^{-s}$。与正文选择 $m=2n$ 的幂指数一致，只是常数不同。

</div>

<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

可将所有符号的先验分布视为有限集合 $\{-1,1\}^m$ 上的均匀概率。初始时没有信息，候选集合为全集。归纳假设某段可能的历史只固定了若干个已揭示符号，其他符号均任意且仍均匀独立。由于算法在该历史下是确定性的，下一采样位置确定；若位置落在所有 bump 的零区，观测为零，与未揭示符号无关；若落在某个 bump 的非零支撑内，则该观测是对应唯一符号乘一个已知非零数。如果符号已知，候选集合不变；否则观测按这一符号的两个值将集合均匀分成两半。对其中任一观测，只有该符号被额外固定，其他符号仍均匀独立。如此归纳至停止时；是否停止也由已知历史决定，不引入额外的未揭示信息。由于支撑两两不交，每次最多固定一个新的符号。

</div>

<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

固定算法内部种子，以 $\mathcal H$ 表示最终历史。设未揭示的符号数为 $u\ge m-n$，由前题条件下它们独立均匀。积分写成 $I(f)=A_m b m^{-1}\sum_j\epsilon_j$，已揭示部分已知，未揭示部分条件均值为零、方差为 $u(A_m b/m)^2$。设算法估计为历史可测的 $Q$，则

$$
\mathbb E[(I(f)-Q)^2\mid\mathcal H]
=\operatorname{Var}(I(f)\mid\mathcal H)
+(\mathbb E[I(f)\mid\mathcal H]-Q)^2
\ge(m-n)(A_m b/m)^2.
$$

若 $Q$ 为复值，只需用其实部作估计，误差的模平方不会更小。对历史平均，再对内部种子平均，仍有此界。由于测试输入族有限，可交换对符号与内部种子的两个非负期望，得到至少一个输入的均方误差不小于右侧。取 $m=2n$、$A_m=C_s^{-1}(2n)^{-s}$，开平方得至少 $\sqrt n(A_m b/(2n))=c_s'n^{-s-1/2}$。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

对于只依赖 $x_j$ 的函数，其他坐标的 Fourier 指标都为零、相应逆权重等于一。因此其多维范数平方为

$$
|\widehat f(0)|^2+\gamma_j^{-1}\sum_{k\ne0}|k|^{2s_j}|\widehat f(k)|^2.
$$

令 $c_j=\min(1,\sqrt{\gamma_j})$，则 $c_j^2\le1$ 且 $c_j^2/\gamma_j\le1$。所以若原一维函数范数不超过一，嵌入多维函数 $c_j f(x_j)$ 的范数平方仍不超过一。它的积分恰为 $c_jI(f)$，任意采样点处的值只依赖于其 $j$ 坐标。对于任何多维采样策略，可定义一维模拟策略：在其每次提出多维点时查询相应 $j$ 坐标，并乘 $c_j$ 返回观测值。该策略具有相同信息历史且查询数不增加，输出除以 $c_j$ 后成为一维积分估计。故多维最坏误差至少为 $c_j$ 倍的一维下界。对确定性和随机自适应算法均适用。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

$p(X)=X^2-18X+70$，根为 $9\pm\sqrt{11}$。因 $A$ 两行 $(1,9-\sqrt{11})$、$(1,9+\sqrt{11})$，对整数 $z=(z_0,z_1)$，

$$
(Az)_1(Az)_2=(z_0+9z_1)^2-11z_1^2
=z_0^2+18z_0z_1+70z_1^2 .
$$

这是整数。如果等于零且 $z_1\ne0$，则 $(z_0+9z_1)/z_1=\pm\sqrt{11}$ 为有理数，矛盾；若 $z_1=0$，等于零迫使 $z_0=0$。因此对非零 $z$ 绝对值至少一。

</div>
<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

展开 $\prod_{j=1}^d (X-6j)$，除首项外每个系数均为带符号的非空乘积的和，至少含一个因子 $6j$，所以均为偶数。常数项 $( -6)^d d!$ 在 $d\ge2$ 时被4整除，减2后模4为2。故 Eisenstein 条件全部成立，包括首项系数一不被2整除，常数项不被4整除。考察 $X=6j\pm1$，第 $j$ 个因子符号变动，其余因子的绝对值至少5且符号不变，因此两个端点乘积异号，绝对值至少 $5^{d-1}>2$，减2后仍异号。每个不交区间 $(6j-1,6j+1)$ 有至少一个根；共有 $d$ 个区间，而多项式次数 $d$，故各恰一根且都简单实根。

</div>
<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

第一盒体积6小于10，最多一个格点。第二盒体积24，最多 $1+24/10=3.4$，点数为整数，故最多3个。具体可将边长2的方向分3段，每个子盒体积8小于10，分别最多一点。证明使用任意两个盒中格点的坐标差，上界仅由各边长决定，不需要其位置。

</div>
<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

若 $Bz=x\in[0,1]^d$，则 $z=N^{1/d}A^{\mathsf T}x$。设 $C_j=\sum_{i=1}^d|A_{ij}|$。第 $j$ 个坐标在区间

$$
\left[N^{1/d}\sum_i\min(A_{ij},0),\
N^{1/d}\sum_i\max(A_{ij},0)\right]
$$

内，边长 $N^{1/d} C_j$。闭区间长度 $L$ 内整数点数至多 $L+1$，故总节点数至多 $\prod_{j=1}^d (1+C_j N^{1/d})\le N\prod_j(1+C_j)$，其中用 $N\ge1$。这给具体且与 $N$ 无关的常数。

</div>
<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

用正文周期化 $H(u)=\sum_z f(B(z+u))$。它的第 $m$ 个 Fourier 系数为 $|\det B|^{-1}\widehat f(Tm)$。平移求积恰为 $|\det B|H(v)$，在 $v$ 处写出绝对收敛的 Fourier 级数，

$$
|\det B| H(v)-I(f)=\sum_{m\ne0}\widehat f(Tm)e^{2\pi i m\cdot v}.
$$

因指数因子模一，由三角不等式所得绝对误差界不变；某些具体函数与平移下的实际误差则可能由于相位抵消而不同。

</div>

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

取以每个频率为中心、边长1的开立方体。最大范数距离至少1使不同立方体内部不交。若中心都在以某点为中心半径 $R$ 的最大范数盒内，则每个立方体在半径 $R+1/2$ 的盒内。由体积比较，点数不超过 $(2R+1)^d$（无穷点可先考察任一有限子集）。固定行中心 $\omega$，按 $j\le|\nu-\omega|_\infty<j+1$ 分层，第 $j$ 层点数至多 $(2j+3)^d$。若核函数绝对值不超过 $C(1+|\nu-\omega|_\infty)^{-M}$，$M>d+1$，则行和至多 $C\sum_{j\ge0}(2j+3)^d(1+j)^{-M}<\infty$；对列中心重复同一证明，故列和也统一有界。

</div>
<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

此时四个项为

$$
\|f\|_2^2+\|\partial_1 f\|_2^2+\|\partial_2 f\|_2^2+\|\partial_1\partial_2f\|_2^2.
$$

Fourier 微分把各导数分别乘以 $2\pi i\omega_1$、$2\pi i\omega_2$ 或它们的乘积，所以在每个频率上四个绝对值平方和为

$$
(1+|2\pi\omega_1|^2+|2\pi\omega_2|^2+|2\pi\omega_1|^2|2\pi\omega_2|^2)|\widehat f(\omega)|^2
=w_1(\omega)|\widehat f(\omega)|^2.
$$

再对格点求和并分别应用第86.1节 Bessel 估计，即得带权采样界。

</div>
<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

块内权重倒数至多常数倍 $2^{-4l}$，块内点数至多常数倍 $2^l/N$，而三个非负整数之和为 $l$ 的组合数是 $\binom{l+2}2$。故倒权重和至多

$$
\frac C N \sum_{l\ge L}\binom{l+2}2\,2^{-3l}
\le\frac{C'}N(1+L)^2 2^{-3L}
\le C'' N^{-4}(1+\log N)^2 .
$$

这里 $L=\lceil\log_2N\rceil$，第二个不等式来自将 $l=L+j$ 分离得到 $\sum_j (1+j)^2 2^{-3j}<\infty$。求积误差由其平方根与混合范数乘积控制，故为 $O(N^{-2}(1+\log N))\|f\|_{H_{\rm mix}^2}$。

</div>
<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

第85章的平移 Poisson 表达式是 $\sum_{m\ne0}\widehat f(Tm)e^{2\pi i m\cdot v}$；取绝对值、使用权重 Cauchy–Schwarz 时，单位模因子不影响任一项。因此误差界与 $v$ 无关。平移后的节点在立方中当且仅当 $z+v\in N^{1/d}A^{\mathsf T}[0,1]^d$，即整数 $z$ 落入原计数盒平移 $-v$ 后的区域。盒的边长不变，所以第85章习题的节点数界 $\prod_j(1+C_jN^{1/d})$ 对所有平移仍成立，可统一把参数 $N$ 设为实际节点预算的固定比例。

</div>
<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

对光滑紧支撑函数，$\widehat f$ 的 $L^1$ 范数由

$$
\|\widehat f\|_1\le
\left(\int_{\mathbb R^d}w_r^{-1}\right)^{1/2}\left(\int w_r|\widehat f|^2\right)^{1/2}
=C_{r,d}\|f\|_{H_{\rm mix}^r}
$$

控制；$r\ge1$ 使逐坐标倒权重可积。Fourier 反演和绝对积分给有界连续函数及同一一致范数界。若 $f_n$ 为定义完备化的光滑 Cauchy 序列，则它在一致范数下亦 Cauchy，极限连续，且各 $f_n$ 在 $\Omega$ 外零，所以极限也在那里零。另一方面范数控制 $L^2$ 差，故该一致极限和完备化的 $L^2$ 元素为同一代表。若 $r=0$，空间权重固定为常数且倒权重在全空间不可积。取光滑紧支撑 bump $\phi$ 且 $\phi(0)=1$，固定内点 $x_0$，设 $f_\epsilon(x)=\epsilon^{-d/2}\phi((x-x_0)/\epsilon)$。充分小 $\epsilon$ 使其支撑在内部，$\|f_\epsilon\|_2=\|\phi\|_2$，但 $f_\epsilon(x_0)=\epsilon^{-d/2}\to\infty$，所以纯 $L^2$ 范数无法控制点取值。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

$U_1(-2)$ 均匀于 $[-4,-2]$，$U_2(5)$ 均匀于 $[5,10]$。由独立性，联合密度为

$$
\frac1{2\cdot5}\mathbf 1_{[-4,-2]\times[5,10]}(x)=\frac1{10}\mathbf 1_{[-4,-2]\times[5,10]}(x).
$$

盒的面积为10，总质量为一；任何盒内点的坐标乘积绝对值至少为10，与原频率的坐标乘积绝对值一致地给出下界。

</div>
<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

对固定非零频率 $y$，随机点的每条边长为 $(b-1)|y_i|$，密度为 $1/[(b-1)^d\prod_i|y_i|]$。其支撑仍在 $D_N$。若给定 $x$ 被该频率盒覆盖，则 $y_i$ 与 $x_i$ 同号，且 $|x_i|/b\le|y_i|\le|x_i|$。设 $p_x=\prod|x_i|$，候选盒体积为 $(1-1/b)^dp_x$，候选数至多 $1+(1-1/b)^dp_x/N$。每项密度至多 $b^d/[(b-1)^dp_x]$，因此

$$
\lambda_{N,b}(x)\le\left(\frac b{b-1}\right)^d\frac1{p_x}+\frac1N
\le\frac{1+(b/(b-1))^d}{N}
$$

于 $D_N$。使用 Tonelli 把频率密度积分起来即得推广。若 $b$ 非常接近1，这个界的常数可以很大；不能据此认为完全没有膨胀时仍有统一密度。

</div>
<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

固定 $U$ 后取 $f_j\in C_c^\infty((0,1)^d)$ 逼近 $f\in H_{\rm mix,0}^r$。连续代表估计给 $f_j\to f$ 一致，节点数和权重有统一界，所以关于 $V$ 的求积也一致收敛。在第86.1节的离散 Bessel 估计中取 $\Lambda=S(U)\mathbb Z^d$，其最大范数分离性仍至少1（坐标乘积差至少 $N$）。因此

$$
\sum_m|\widehat f_j(S(U)m)-\widehat f(S(U)m)|^2
\le C_d\|f_j-f\|_2^2\longrightarrow0.
$$

固定 $U$ 的条件均方等式两端均收敛，故对 $f$ 仍成立。均匀平移使 $e^{2\pi i m\cdot V}$ 的不同频率在积分中正交；独立于 $U$ 则保证给定膨胀后的条件分布仍为该均匀分布。若不满足这些条件，一般不能再用原正交公式，必须单独检查条件平移分布的 Fourier 系数。

</div>
<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

只用一个 $U$ 时，给定非零 $y=Tm$，随机频率落在直线线段 $[y,2y]$ 上。在 $d\ge2$ 时此线段的 $d$ 维 Lebesgue 测度是零，故其概率测度对 Lebesgue 测度不是绝对连续的。

选择任意一个 $m_0\ne0$，令 $h=\mathbf 1_{[Tm_0,2Tm_0]}$。由于该线段包含于 $D_N$，有 $\int_{D_N}h(x)dx=0$，但

$$
\mathbb E_U\sum_{m\ne0}h(UTm)\ge\mathbb E_U h(UTm_0)=1.
$$

因此同类连续积分控制对所有非负可测函数必失败。本例只否定这个密度论证，不自动否定对某些更窄函数类可能成立的其他估计。

</div>
<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

设 $Q_1,\ldots,Q_k$ 独立同分布，$\overline Q=k^{-1}\sum_i Q_i$。由每个规则无偏，平均仍无偏。若 $E_i=Q_i-I$，不同误差独立、均值零（对复函数用共轭乘积），故

$$
\mathbb E|\overline Q-I|^2=k^{-2}\sum_i\mathbb E|E_i|^2=k^{-1}\mathbb E|Q_1-I|^2.
$$

由单规则误差界及 $N\asymp n/k$，

$$
\left(\mathbb E|\overline Q-I|^2\right)^{1/2}
\le C k^{-1/2}(n/k)^{-r-1/2}\|f\|
=C k^r n^{-r-1/2}\|f\|.
$$

这里 $r>0$，故在固定总预算、仅比较此最坏误差上界时，拆成很多小规则并不优于一个充分大的规则。不过重复独立查询可用于估计实际随机误差；那是另一项目标。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

$\int_0^1t^2(1-t)^2dt=1/3-1/2+1/5=1/30$，所以 $c_2=30$，

$$
\psi(t)=10t^3-15t^4+6t^5,\qquad
\psi'(t)=30t^2(1-t)^2.
$$

$\psi'(1/2)=30/16=15/8$，积分 $\int_0^1\psi'=1$ 由端点 $\psi(1)=1,\psi(0)=0$ 得到。因为变换函数为 $f(\psi(t))\psi'(t)$，即使 $f(0),f(1)$ 非零，额外的 $\psi'$ 在两个端点都二阶消失。变换函数的零延拓因而可保持所需的一阶 Sobolev 正则性；不必改动原数据边界值。

</div>
<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

直接求导得

$$
(f(\psi)\psi')'=f'(\psi)(\psi')^2+f(\psi)\psi''.
$$

由 $|a+b|^2\le2|a|^2+2|b|^2$，再换元 $x=\psi(t)$，可得

$$
\|(T_\psi f)'\|_2^2\le
2\|\psi'^3\|_\infty\|f'\|_2^2
+2\|(\psi'')^2/\psi'\|_\infty\|f\|_2^2.
$$

第一项中的 $\psi'^3$ 来自 $(\psi')^4$ 除掉 Jacobian $\psi'$。对 $p=2$，$\psi''=60t(1-t)(1-2t)$，所以在开区间

$$
\frac{(\psi'')^2}{\psi'}=120(1-2t)^2\le120,\qquad
\psi'^3\le(15/8)^3.
$$

同时 $\|T_\psi f\|_2^2\le\|\psi'\|_\infty\|f\|_2^2$。连同导数估计给出完整一维一阶范数界。

</div>
<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

固定 $y$，对第一坐标用一元不等式得

$$
|f(x,y)|\le\int_0^1|f(s,y)|ds+\int_0^1|\partial_1 f(s,y)|ds .
$$

对右侧每个被积函数，在第二坐标同样应用一元不等式，升为二维积分，得到

$$
|f(x,y)|\le \|f\|_1+\|\partial_1f\|_1+\|\partial_2 f\|_1+\|\partial_1\partial_2 f\|_1
\le 2\|f\|_{\mathcal H^1}.
$$

最后使用立方体积为一的 $L^2$ 到 $L^1$ 界，再对四项用 Cauchy–Schwarz。若光滑函数序列在 $\mathcal H^1$ 中 Cauchy，则由此式在一致范数中 Cauchy，从而收敛至连续函数，此连续极限也等于原 $L^2$ 极限几乎处处。两个等价序列之差范数趋零，故产生同一连续代表。该界也对连续代表保持成立。

</div>
<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

同样定义 $M$ 个符号及幅值 $aM^{-r}$。范数估计仍与 $M$ 无关，给定预算 $n$ 的算法最多确定 $n$ 个符号。于是平均平方误差至少 $\lambda^2 M^{-2r-2}(M-n)$。取 $M=cn$，则此量为

$$
\lambda^2 n^{-2r-1}\frac{c-1}{c^{2r+2}}.
$$

对 $c>1$，函数 $(c-1)c^{-2r-2}$ 的导数为

$$
c^{-2r-3}\big(2r+2-(2r+1)c\big).
$$

它在 $c_*=(2r+2)/(2r+1)$ 处由正变负，且两端趋零，因此这是唯一最大点。整数预算下可选附近整数 $M>n$ 并重新计算常数；正文用简单的 $M=2n$ 已足以确定最优指数。

</div>
<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

对固定算法种子及观测历史 $\mathcal H$，设已知符号指标集为 $K$，真实积分为 $Z=\lambda M^{-r-1}\sum_j\epsilon_j$。未读符号在该条件下独立且对称，故

$$
\mathbb E[Z\mid\mathcal H]=\lambda M^{-r-1}\sum_{j\in K}\epsilon_j,\quad
\operatorname{Var}(Z\mid\mathcal H)=\lambda^2 M^{-2r-2}(M-|K|).
$$

对任意由历史确定的估计 $a(\mathcal H)$，展开平方误差，交叉项的条件均值为零，有

$$
\mathbb E[(Z-a(\mathcal H))^2\mid\mathcal H]
=\operatorname{Var}(Z\mid\mathcal H)+(\mathbb E[Z\mid\mathcal H]-a(\mathcal H))^2 .
$$

因此条件均值恰为最优估计，条件方差是精确最小值。即使将输出任意非线性化，第二项仍非负。自适应选点能改变已知指标集 $K$，但每一步的位置由已有历史决定，任何未读符号都不参与确定下一位置；若下一观测非零，也至多暴露其中一个。由逐步归纳，每个历史条件下未读符号仍独立均匀。于是 $|K|\le n$ 保证同样的方差下界，算法种子的随机性无法使这一逐条件不等式失效。

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

因为倒权重为非负乘积，Tonelli 给

$$
\int_{\mathbb R^d}w_{\boldsymbol r}(\xi)^{-1}d\xi
=\prod_i\int_\mathbb R (1+|2\pi\xi_i|^2)^{-r_i}d\xi_i .
$$

每个一维积分在任意有限区间有限，且在 $|\xi_i|\to\infty$ 被积函数与 $|\xi_i|^{-2r_i}$ 相差常数因子，所以可积恰当且仅当 $2r_i>1$。所有一维积分均严格正，因而乘积有限当且仅当每个 $r_i>1/2$。

在该条件下，可在 Fourier 反演中用 Cauchy–Schwarz 得 $\|f\|_\infty\le\|\widehat f\|_1\le\|w_{\boldsymbol r}^{-1}\|_1^{1/2}\|f\|_{\boldsymbol r}$，从而控制所有点的取值。条件未满足时，该特定积分证明失效；此处没有单凭积分发散就断言其他具有额外结构的函数空间也不能控制点值。

</div>
<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

实数 $a,b$ 满足 $|a+b|^2\le2|a|^2+2|b|^2$，故

$$
1+|2\pi(a+b)|^2\le2(1+|2\pi a|^2)(1+|2\pi b|^2).
$$

以 $a=\xi_i,b=\lambda_i-\xi_i$ 逐坐标替入、取 $r_i/2$ 次方并相乘，得到 $\sqrt{w_{\boldsymbol r}(\lambda)}\le 2^{(\sum_i r_i)/2}\sqrt{w_{\boldsymbol r}(\xi)}\sqrt{w_{\boldsymbol r}(\lambda-\xi)}$。

对任意中心 $\xi$，分离点在最大范数半径 $j+1$ 的闭盒中至多 $(2j+3)^d$ 个：其中心边长1的开盒两两不交，而且都包含在半径 $j+3/2$ 的扩展盒中。利用 $K(z)\le C_M(1+\|z\|_\infty)^{-M}$ 及整数距离分层，

$$
\sum_{\lambda\in\Lambda}K(\lambda-\xi)
\le C_M\sum_{j=0}^\infty (2j+3)^d(1+j)^{-M}<\infty
$$

对 $\xi$ 一致成立，只要 $M>d+1$。此界即与 $\Lambda$ 的数量和具体位置无关的统一主控。

</div>
<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

$r_*=1,\nu=2$，非临界坐标为第二坐标。若 $s_2=t$、总层级 $\ell$，第一、第三坐标的层级合计 $\ell-t$，共有 $\ell-t+1$ 种。权重因子为 $2^{-2(3/2-1)t}=2^{-t}$，故

$$
\sum_{s_1+s_2+s_3=\ell}2^{-2\sum_i(r_i-r_*)s_i}
=\sum_{t=0}^\ell(\ell-t+1)2^{-t}\le2(\ell+1).
$$

代入倒权重层级和，得到 $O(N^{-2}(1+\log N))$；开平方后确定性误差率为

$$
|Q_N(f)-I(f)|\le C N^{-1}(1+\log N)^{1/2}\|f\|_{\boldsymbol r}.
$$

对数的平方根来自两个临界方向，而不是总维数3。

</div>
<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

这里 $r_*=3/4,\nu=1$，第二坐标非临界。给定总层级 $\ell$，固定非临界层级 $s_2=t$ 后，临界坐标 $s_1=\ell-t$ 唯一确定。因此

$$
\sum_{s_1+s_2=\ell}2^{-2\sum_i(r_i-r_*)s_i}
=\sum_{t=0}^\ell 2^{-t}\le2 .
$$

由 $2r_*-1=1/2$，取 $L=\lceil\log_2N\rceil$，

$$
\frac1N\sum_{\ell\ge L}2^{-\ell/2}
=\frac{2^{-L/2}}{N(1-2^{-1/2})}
=O(N^{-3/2}).
$$

所以倒权重尾和是 $O(N^{-3/2})$，确定性误差上界为 $CN^{-3/4}\|f\|_{\boldsymbol r}$。单临界方向只允许一个剩余层级，未产生多项式层级计数，因而没有对数因子。

</div>
<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

若 $r_i\in\mathbb N$，二项式展开给

$$
w_{\boldsymbol r}(\xi)=\sum_{0\le\alpha_i\le r_i}
\left(\prod_i\binom{r_i}{\alpha_i}\right)|\prod_i(2\pi \xi_i)^{\alpha_i}|^2.
$$

逐项积分并使用 Fourier 微分公式及 Plancherel，

$$
\|f\|_{\boldsymbol r}^2=\sum_{0\le\alpha_i\le r_i}
\left(\prod_i\binom{r_i}{\alpha_i}\right)\|\partial^\alpha f\|_2^2.
$$

第89.2节的证明不需要这个有限和：用固定支撑引入 $\chi$，在 Fourier 侧直接利用 $\sqrt w$ 的乘法比较与快速衰减，再对离散频率用分离计数和 Cauchy–Schwarz。因此只要求权重指数为相应正实数，即可证明同样的加权取样界；不需要给每个分数阶导数赋予局部支撑性质。

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

由条件平移方差公式及第87章密度引理，$\mathbb E|Q-I|^2\le(2^d+1)N^{-1}\int_{D_N}|\widehat f|^2$。在 $D_N$，因为所有 $r_i\ge r_*$ 且每个权重的底数至少一，

$$
w_{\boldsymbol r}(\xi)\ge\prod_i(1+|2\pi\xi_i|^2)^{r_*}
\ge(2\pi)^{2dr_*}N^{2r_*}.
$$

于是 $\int_{D_N}|\widehat f|^2\le(2\pi)^{-2dr_*}N^{-2r_*}\|f\|_{\boldsymbol r}^2$，代入并开平方，得随机误差上界 $CN^{-r_*-1/2}\|f\|_{\boldsymbol r}$。当 $\boldsymbol r=(2/3,1,5/4)$，$r_*=2/3$，指数为 $2/3+1/2=7/6$，即 $O(N^{-7/6})$。这里没有依赖最小指数是否为整数。

</div>
<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

设 $v=M^{-3/4}\sum_j\epsilon_j\varphi(Mx-j)$，$|\epsilon_j|\le1$。由不交支撑及一元缩放，

$$
\|v\|_2^2\le M^{-3/2}\|\varphi\|_2^2,\qquad
\|v'\|_2^2\le M^{1/2}\|\varphi'\|_2^2 .
$$

因此 $\|v\|_{(0)}^2=O(M^{-3/2})$，$\|v\|_{(1)}^2=\|v\|_2^2+\|v'\|_2^2=O(M^{1/2})$。由相邻整数插值（$\theta=3/4$），

$$
\|v\|_{(3/4)}^2
\le(\|v\|_{(0)}^2)^{1/4}(\|v\|_{(1)}^2)^{3/4}
\le C M^{-(3/2)/4+(1/2)(3/4)}=C.
$$

次数恰好抵消，故范数一致有界，而且与符号配置无关。

</div>
<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

对整数 $u\ge0$，普通微分保持各 bump 的支撑，且

$$
v_\epsilon^{(u)}(x)=M^{u-s}\sum_j\epsilon_j\varphi^{(u)}(Mx-j).
$$

不同 $j$ 的被积函数支撑不交，所以平方范数可直接相加。再令 $y=Mx-j$，每项积分因子为 $1/M$，得到

$$
\|v_\epsilon^{(u)}\|_2^2=M^{2u-2s-1}\|\varphi^{(u)}\|_2^2\sum_j|\epsilon_j|^2.
$$

一般分数阶 Fourier 导数由乘子定义，不再是局部微分，其作用后的函数可在原支撑之外非零，所以原 bump 支撑不交不意味着分数阶导数支撑不交，也不能直接抹去所有交叉内积。正文使用两个相邻整数阶的精确缩放及 Fourier 权重 Hölder 插值，避开这个障碍。

</div>
<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

使用 $M>n$ 个符号，固定算法种子，任意历史至多揭示 $n$ 个符号；剩余独立均匀符号至少 $M-n$ 个，故真实积分的条件方差至少 $\lambda^2 M^{-2s-2}(M-n)$。取 $M=cn$（忽略整数约束），得到

$$
\lambda^2 n^{-2s-1}(c-1)c^{-2s-2}.
$$

对 $c>1$，常数因子导数为 $c^{-2s-3}[(2s+2)-(2s+1)c]$。因此最大点为 $c=(2s+2)/(2s+1)$，在其左侧递增、右侧递减。取 $M=2n$ 不一定优化常数，但仍保证相同的最优代数阶；可取附近整数，并依据原始公式调整常数。

</div>
<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

在零输入上运行确定性算法，其每一步查询由此前全零的观测值确定。记录至多 $n$ 个位置后，选 $M=2n$ 个第一坐标条带的未被查询部分构造 $f_+$：在未查询条带取系数1，其余取0。另令 $f_-=-f_+$。两函数在记录的全部位置均为零（条带边界处 bump 也为零）。归纳地，算法在任一非零输入上的第一步位置与零输入相同，所获值同为零；若前 $j$ 步相同，则下一位置与零输入仍相同，所获值也同为零。故在全部步骤及输出上不可区分。

两输入积分相反且绝对值至少 $\lambda (2n)^{-s-1}n$，所以共同输出无法同时在这一量以下逼近两个积分。这给确定性最坏误差下界 $c n^{-s}$。

第89章的确定性上界是 $Cn^{-s}(1+\log n)^{(\nu-1)/2}$。当唯一最弱方向（$\nu=1$）时，与下界完全匹配；多于一个最弱方向时，本下界并未匹配上界的对数因子，尚不能由这一论证确定完全最优的对数率。

</div>

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

对每个方向 $i$ 有 $2^{j_i}$ 个二进开区间，笛卡尔积形成 $\prod_i2^{j_i}=2^m$ 个开盒。每个样本点投影在至多一个盒内部，因为同层一维开区间不交；若在网格边界，则不属于任何盒内部。故至多 $n$ 个盒内有样本，至少 $2^m-n$ 个开盒内无样本。

设 $\varphi$ 紧支撑于 $(0,1)$，则乘积 $\prod_i\varphi(2^{j_i}x_i-k_i)$ 的支撑紧包含于对应开盒。因此空盒内的函数不可能在任何样本点非零，网格边界的样本也处处取零。盒内函数积分随变量替换产生因子 $2^{-m}$，每个空盒贡献 $2^{-m}(\int\varphi)^\nu$。当 $2^m\ge2n$ 时至少半数盒为空，故每层总积分至少 $(\int\varphi)^\nu/2$。

</div>

<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

逐坐标求导，

$$
\partial^{\boldsymbol\beta}F_{\boldsymbol j}
=\sum_{\boldsymbol k\in\mathcal E_{\boldsymbol j}}
\prod_i2^{j_i\beta_i}\varphi^{(\beta_i)}(2^{j_i}x_i-k_i).
$$

由于所有求导项仍支撑在彼此不交的盒内部，平方范数恰为各项的平方范数之和，再逐坐标换元，得到

$$
\|\partial^{\boldsymbol\beta}F_{\boldsymbol j}\|_2^2
=|\mathcal E_{\boldsymbol j}|\,2^{-m}\prod_i 2^{2j_i\beta_i}
\|\varphi^{(\beta_i)}\|_2^2.
$$

因空盒数不超过 $2^m$，当每个 $\beta_i\in\{0,M\}$ 时范数至多 $C 2^{\sum_i j_i\beta_i}$。在频带 $I_{\boldsymbol l}$ 上，若 $l_i>j_i$，该坐标必有 $l_i\ge1$，从而 $|2\pi\xi_i|\ge2\pi 2^{l_i-1}$。选择这些方向的 $\beta_i=M$，其余为0，由 Plancherel 得

$$
\|\widehat F_{\boldsymbol j}\mathbf1_{I_{\boldsymbol l}}\|_2
\le C 2^{-M\sum_{l_i>j_i}(l_i-j_i)}.
$$

乘权重上界 $C2^{s|\boldsymbol l|_1}$，拆成 $2^{s|\boldsymbol j|_1}$ 乘坐标比例，得高频衰减 $2^{-(M-s)(l_i-j_i)}$ 与低频衰减 $2^{-s(j_i-l_i)}$。若 $l_i=0$，必是低频方向，不需要对接近零的 Fourier 乘子取倒数，而其权重有统一常数上界。取两种衰减指数的最小值 $\delta>0$ 就得到统一核。

</div>

<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

对有限支撑核 $K$，卷积是平移 $h(\cdot-u)$ 的有限线性组合，$\ell^2$ 三角不等式与平移等距性给 $\|K*h\|_2\le\sum_u|K(u)|\|h\|_2$。一般 $\ell^1$ 核用有限截断逼近，右侧尾和趋零，所得卷积在 $\ell^2$ 完备性下收敛，估计保持。这里 $K(u)=2^{-\delta|u|_1}$ 的和恰为

$$
\left(\frac{1+2^{-\delta}}{1-2^{-\delta}}\right)^\nu<\infty.
$$

由前题频带估计，$F=\sum_{\boldsymbol j\in\mathcal J_m}F_{\boldsymbol j}$ 的频带权重能量根被 $C2^{sm}(K*\mathbf1_{\mathcal J_m})(\boldsymbol l)$ 控制。所有频带不相交，所以总能量根是各频带根的 $\ell^2$ 范数；用卷积估计后，$\|\mathbf1_{\mathcal J_m}\|_{\ell^2}=\sqrt{J_m}$，得到 $C2^{sm}\sqrt{J_m}$。直接在整个 Fourier 空间使用三角不等式只会给出与 $J_m$ 成正比的界，不能捕捉不同尺度频带间的衰减。

</div>

<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

先将算法作用于恒零函数并记录其实际查询点 $P$，至多 $n$ 个。令 $m$ 是满足 $2^m\ge2n$ 的最小整数，构造归一化函数

$$
f(x)=c2^{-sm}J_m^{-1/2}
\sum_{\boldsymbol j\in\mathcal J_m}F_{\boldsymbol j}(x_1,\ldots,x_\nu)
\prod_{i>\nu}\eta(x_i).
$$

前题给出其混合范数不超过1（选择统一的小正常数 $c$），且在 $P$ 上为零。算法的初次查询对三种输入相同，因为尚无历史。若此前查询与结果相同，则确定性自适应规则的下一查询及停止判断相同；下一查询已在 $P$ 中，三种输入结果仍为零。归纳证明全部历史与输出相同。

设输出为 $a$。$|a-I(f)|+|a+I(f)|\ge2 I(f)$，故最坏误差至少 $I(f)$。每层积分有统一正常数下界，故
$I(f)\ge c'2^{-sm}\sqrt{J_m}$。由 $2^m<4n$ 与 $J_m=\binom{m+\nu-1}{\nu-1}\asymp(1+m)^{\nu-1}$，得到
$c''n^{-s}(1+\log n)^{(\nu-1)/2}$。该下界适用于非线性恢复和自适应取点，因它只依赖相同观测历史。

</div>

<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

由第91章及第89至90章上界，确定性最优阶为 $n^{-s}(1+\log n)^{(\nu-1)/2}$，随机均方根最优阶为 $n^{-s-1/2}$：

| $\boldsymbol r$ | $s$ | $\nu$ | 确定性 | 随机均方根 |
|---|---:|---:|---|---|
| $(1,2,3)$ | 1 | 1 | $n^{-1}$ | $n^{-3/2}$ |
| $(3/2,3/2,2)$ | $3/2$ | 2 | $n^{-3/2}(1+\log n)^{1/2}$ | $n^{-2}$ |
| $(2,2,2,3)$ | 2 | 3 | $n^{-2}(1+\log n)$ | $n^{-5/2}$ |

若只取一种盒形状，便只有一层函数；它的积分是统一常数，混合能量至多 $C2^{sm}$，归一化后只给 $n^{-s}$。额外的对数来自同一体积的不同矩形形状数 $J_m\asymp(1+m)^{\nu-1}$，相加后积分增长为 $J_m$，近正交使能量只增长为 $\sqrt{J_m}$，两者之比产生对数平方根。

</div>

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

$l=0$ 时条件 $1\le1+|k|<2$ 仅允许 $k=0$。若 $l\ge1$，则 $|k|$ 为从 $2^l-1$ 到 $2^{l+1}-2$ 的连续 $2^l$ 个正整数，每个有两种符号，因此 $|A_l|=2^{l+1}$。矩形频带中的权重介于 $2^{\sum_i r_i l_i}$ 与 $2^{\sum_i r_i l_i+\sum_i r_i}$ 之间，格点数介于 $2^{|\boldsymbol l|_1}$ 与 $2^d2^{|\boldsymbol l|_1}$ 之间。

如果 $\sum_i r_i l_i\le\log_2 T-\sum_i r_i$，该频带的全部点进入 $\Lambda(T)$；反之若它有任意点进入，必有 $\sum_i r_i l_i\le\log_2T$。求和得到所需夹逼。若另一权重 $\widetilde W$ 满足 $cW\le\widetilde W\le CW$，则 $\Lambda(T/C)\subset\widetilde\Lambda(T)\subset\Lambda(T/c)$。固定缩放不改变 $T^{1/s}(1+\log T)^{\nu-1}$ 的数量级，因此权重等价保持最终结果。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

取 $q=\lfloor t/s\rfloor$，和式 $S_*(t)=\sum_{j=0}^{q}2^j\binom{j+\nu-1}{\nu-1}$ 的最后一项给下界 $2^q\binom{q+\nu-1}{\nu-1}$；用二项式系数的单调性及几何和给上界 $2^{q+1}\binom{q+\nu-1}{\nu-1}$。故 $S_*(t)\asymp2^{t/s}(1+t)^{\nu-1}$。

分组非临界指标 $\boldsymbol v$，其对应临界部分预算为 $L-\sum_{i>\nu}r_i v_i$。代入上式并用其中多项式因子至多 $(1+L)^{\nu-1}$，得到

$$
S(L)\le C2^{L/s}(1+L)^{\nu-1}
\prod_{i>\nu}(1-2^{1-r_i/s})^{-1}.
$$

下界取全部非临界指标为零。若 $\nu=1$，格点数为 $T^{1/s}$ 量级，没有对数；若 $\nu=d$，格点数为 $T^{1/s}(1+\log T)^{d-1}$，因为所有方向共享最小光滑指数。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

对 Fourier 基按权重非减排列，前 $n$ 项正交投影的尾平方误差满足

$$
\sum_{j>n}|\widehat f(\boldsymbol k_j)|^2
\le w_{n+1}^{-2}\sum_{j>n}w_j^2|\widehat f(\boldsymbol k_j)|^2
\le\sigma_{n+1}^2.
$$

这是使用 $n$ 个 Fourier 积分读数可达到的上界。对任意其他算法，在零函数上取得其至多 $n$ 个连续线性泛函，并将它们限制在前 $n+1$ 个 Fourier 基的线性空间，齐次系统的核有非零向量 $g$。将它归一化使 $H_{\boldsymbol r}$ 范数为1，可知其 $L^2$ 范数至少 $1/w_{n+1}$。由于所有这些泛函在 $g$ 上为零，对 $g,-g,0$ 的实际自适应过程逐步归纳仍一致，最终输出同一 $h$。

三角不等式 $\|g-h\|_2+\|-g-h\|_2\ge 2\|g\|_2$ 给下界。实值空间时，常数基加每对 $k,-k$ 的归一化实余弦和正弦，具有相同的逐基权重和正交性；实维数恰一个常数再加每对两个，故按实线性条件得到同样证明。

</div>

<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

第一种 $s=1,\nu=2$，所以

$$
|\Lambda(T)|\asymp T(1+\log T),\quad
a_n\asymp n^{-1}(1+\log n),\quad
n(\epsilon)\asymp\epsilon^{-1}(1+\log(1/\epsilon)).
$$

第二种 $s=2,\nu=3$，因此

$$
|\Lambda(T)|\asymp T^{1/2}(1+\log T)^2,\quad
a_n\asymp n^{-2}(1+\log n)^4,\quad
n(\epsilon)\asymp\epsilon^{-1/2}(1+\log(1/\epsilon))^2.
$$

其中信息预算也可不显式反解 $a_n$，直接按阈值 $W<1/\epsilon$ 保留所有奇异值大于 $\epsilon$ 的方向即可；下界说明这些方向数是必需的，阈值相等一层的处理不改变数量级。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

若各 $r_i>1/2$，则 $\sum_{\boldsymbol k}W(\boldsymbol k)^{-2}<\infty$。Cauchy–Schwarz 给

$$
\sum_{\boldsymbol k}|\widehat f(\boldsymbol k)|
\le\|f\|_{H_{\boldsymbol r}}
\left(\sum_{\boldsymbol k}W(\boldsymbol k)^{-2}\right)^{1/2}.
$$

因此 Fourier 级数绝对一致收敛，表示一个连续版本，每个点值有界线性。

若 $0<r_1\le1/2$，令 $S_N=\sum_{k=-N}^N (1+|k|)^{-2r_1}$，它随 $N\to\infty$ 发散。取

$$
f_N(x)=S_N^{-1/2}\sum_{k=-N}^N(1+|k|)^{-2r_1}e^{2\pi ikx_1}.
$$

由于仅在第一坐标非零，范数平方为 $S_N^{-1}\sum_{k=-N}^N(1+|k|)^{-2r_1}=1$。而 $f_N(0)=\sqrt{S_N}\to\infty$。此构造还是实值的，因为相反频率系数成对相同。因此点值泛函在整个 Hilbert 空间上不能有界延拓。可是每个 Fourier 系数总满足 $|\widehat f(k)|\le W(k)^{-1}\|f\|_{H_{\boldsymbol r}}$，所以仍然是连续线性信息；本章线性信息误差的结论依旧适用。

</div>

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

每个 Fourier 基函数绝对值处处为1，所以 $\|v(x)\|^2=m$。Gram 期望的第 $(j,k)$ 项为 $\int\overline{e_j(x)}e_k(x)dx$，由环面上的 Fourier 正交关系恰为 Kronecker 符号。令 $Y=vv^*$，则 $Y^2=v(v^*v)v^*=mY$，故 $Y/m$ 是正交投影，$Y$ 的特征值为 $m$ 及其余零值。由谱函数计算，对实 $t$，

$$
e^{-tY}=I_m+(e^{-tm}-1)Y/m.
$$

因此当 $X$ 为均匀点时，$\mathbb E e^{-tY}=[1+(e^{-tm}-1)/m]I_m$。这条标量倍数单位矩阵的期望恒等式，正好用于后续非交换迹的条件计算。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

令 $\alpha=1+(e^{-tm}-1)/m$，$S_i=\sum_{j\le i}Y_j$。使用 Golden–Thompson 得

$$
\operatorname{tr}e^{-t S_i}\le
\operatorname{tr}(e^{-t S_{i-1}}e^{-tY_i}).
$$

给定前 $i-1$ 次位置，$e^{-t S_{i-1}}$ 已固定，$Y_i$ 独立，故 $\mathbb E[e^{-tY_i}\mid X_1,\ldots,X_{i-1}]=\alpha I_m$。于是 $\mathbb E\operatorname{tr}e^{-t S_i}\le\alpha\mathbb E\operatorname{tr}e^{-t S_{i-1}}$，归纳给 $m\alpha^N$（$S_0=0$）。

若 $\lambda_{\min}(G)<1/2$，则 $\operatorname{tr}e^{-tS_N}>e^{-tN/2}$，所以 Markov 不等式给上界 $me^{tN/2}\alpha^N$。取 $t=1/m$，由 $\log\alpha\le(e^{-1}-1)/m$，指数为 $-(1/2-e^{-1})N/m$，且 $1/2-e^{-1}>1/8$，得到所求。独立性用在每次条件期望能够替换为相同的 $\alpha I_m$，并未要求矩阵本身两两可交换。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

设每组候选位置满足 $\mathcal G$ 的概率为 $p\ge1/2$，并令各候选组相互独立。第一组接受的编号 $J$ 服从 $\mathbb P(J=k)=(1-p)^{k-1}p$，因此几乎必然有限且 $\mathbb EJ=1/p\le2$。若事件 $A$ 关于某一组候选位置，则接受组落在 $A$ 中的概率是

$$
\sum_{k\ge1}(1-p)^{k-1}\mathbb P(A\cap\mathcal G)
=\mathbb P(A\cap\mathcal G)/p
=\mathbb P(A\mid\mathcal G).
$$

在拒绝或检查阶段只用位置和已知基函数，未读取 $f$，所以实际评价未知函数的次数为接受组的 $N$。总候选位置数为 $NJ$，平均不超过 $2N$。如果把候选位置计算、Gram 检查也计入开销，则算法确有额外随机预处理成本，但其函数查询预算仍严格为 $N$ 次。

</div>

<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

写 $f=P_mf+h$，其中 $h$ 与基空间正交，正规方程给 $G(\widehat a-a)=z=N^{-1}\sum_i v(X_i)h(X_i)$。独立均匀采样下，$\mathbb E[v(X_i)h(X_i)]=0$；对不同样本编号，交叉项期望以独立性分解成两个零均值的乘积，所以

$$
\mathbb E\|z\|^2=N^{-2}\sum_i m\mathbb E|h(X_i)|^2
=m\|h\|_2^2/N.
$$

接受设计服从条件律；接受事件依赖于全部位置，给定它并不能保留每个位置的均匀独立性。因此不应声称条件下 $z$ 仍零均值，正确处理是 $\mathbb E(\|z\|^2\mid\mathcal G)\le\mathbb E\|z\|^2/\mathbb P(\mathcal G)\le2m\|h\|_2^2/N$。同时条件下 $\|G^{-1}\|\le2$，所以 $\mathbb E\|\widehat a-a\|^2\le8m\|h\|_2^2/N$。最后由正交误差分解 $\|f-\widehat f\|_2^2=\|h\|_2^2+\|\widehat a-a\|^2$，得到本章误差证书。

</div>

<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

$\boldsymbol r=(1,1,3)$ 时 $s=1,\nu=2$，第92章最优确定性线性信息误差量级是 $N^{-1}(1+\log N)$；本章随机点值最小二乘给 $N^{-1}(1+\log N)^2$ 的均方根上界。

$\boldsymbol r=(2,2)$ 时 $s=2,\nu=2$，线性信息最优宽度为 $N^{-2}(1+\log N)^2$；本章点值恢复上界为 $N^{-2}(1+\log N)^4$。

前者确实是第92章特定信息模型的精确最优数量级；后者只是由良好 Gram 设计与 $m\log m$ 过采样推出的一种算法上界。由于两类信息和随机性模型不同，不能由理想线性宽度直接证明随机点值上界的额外对数因子是必要的。本章证明的是可获得的恢复误差而非所有点值方法的最优性。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

设计矩阵 $A$ 满足 $A^*A=NG$。在良好设计上，$G$ 可逆，最小二乘反算子 $L=(A^*A)^{-1}A^*$ 的平方范数等于 $LL^*$ 的最大特征值，而

$$
LL^*=(A^*A)^{-1},\qquad\|L\|^2=1/(N\lambda_{\min}(G))\le2/N.
$$

因此当 $|\xi_i|\le\delta$ 时，$\|L\xi\|\le\sqrt{2/N}\sqrt N\delta=\sqrt2\delta$。

对于下界取 $f_+=\delta,f_-=-\delta$（$\delta\le1$），其 Sobolev 范数均为 $\delta$。分别令每次噪声为 $-\delta$ 或 $+\delta$，得到完全相同的零读数序列。即便算法有随机种子，对同一个种子也会产生相同查询历史和相同输出 $h$。由 $\|f_+-f_-\|_2=2\delta$，两误差范数之和至少 $2\delta$，故两平方误差之和至少 $2\delta^2$。对种子取期望后至少一个输入的均方误差不小于 $\delta^2$。所以均方根风险的平台下界为 $\delta$，允许算法随机化与自适应也无法避免。

</div>

<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

给定最终接受位置，$z$、$G$、$A$ 皆确定，而噪声向量 $\xi$ 条件均值零、协方差 $\sigma^2I_N$。因此

$$
\mathbb E(L\xi\mid X)=0,\qquad
\operatorname{Cov}(L\xi\mid X)=L(\sigma^2 I_N)L^*
=\sigma^2(A^*A)^{-1}=(\sigma^2/N)G^{-1}.
$$

均方范数等于此协方差的迹，所以不超过 $2\sigma^2m/N$。总系数误差为 $G^{-1}z+L\xi$，其交叉项在给定位置后通过 $\mathbb E(L\xi\mid X)=0$ 消失；完全不需要 $\mathbb E(z\mid\mathcal G)=0$。剩余混叠误差直接由第93章非负平方的条件估计控制。最终再加上正交尾误差，得风险上界。

</div>

<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

$f_\varepsilon=a\sum_{j=1}^m\varepsilon_j e_j$ 的混合 Sobolev 范数平方是 $a^2\sum_{j=1}^m w_j^2$，因为 Fourier 权重按非减排序，该值至多 $a^2 m w_m^2$，当 $a\le1/(w_m\sqrt m)$ 时属于单位球。两个只差一个符号的输入之差为 $\pm2ae_j$，其逐点绝对值至多 $2\sqrt2a$。

对同一历史和独立算法种子，两种参数下下一查询位置由同一规则给定；相应的条件观测密度分别为 $p_i(y\mid\text{history})$ 与 $q_i(y\mid\text{history})$，均为方差 $\sigma^2$ 的正态且均值差绝对值至多 $2\sqrt2a$。直接积分正态对数似然比得条件相对熵为均值差平方除以 $2\sigma^2$，不超过 $4a^2/\sigma^2$。由联合密度按条件逐项分解，对数比成为 $\sum_i\log(p_i/q_i)$，在参数 $\varepsilon$ 下逐步取条件期望，得

$$
\operatorname{KL}(P_\varepsilon\mid P_{\varepsilon'})
\le 4Na^2/\sigma^2.
$$

随机种子分布与输入无关，所以比较两联合律时其密度部分抵消；查询选择的适应性由逐条件历史的似然分解完全覆盖。若算法在不足 $N$ 步停止，添加不会影响输出的额外查询仍给同样预算下界。

</div>

<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

取 $a=\min(1/(w_m\sqrt m),\sigma/(4\sqrt N))$。上题给相邻符号输入的相对熵至多 $1/4$，由 Pinsker 得总变差小于 $1/2$。针对第 $j$ 坐标，将参数两两配成只差这一符号的组合。任何由恢复函数给出的符号判定是观测及种子的可测函数。对一对相邻参数，正负判错的概率之和至少 $1-\|P_\varepsilon-P_{\varepsilon'}\|_{\rm TV}\ge1/2$，因此对所有符号参数均匀平均，每个坐标错判概率至少 $1/4$。

由 Bessel 不等式和符号判错意味着系数平方误差至少 $a^2$，得到

$$
\sup_\varepsilon\mathbb E_\varepsilon\|\widehat f-f_\varepsilon\|_2^2
\ge 2^{-m}\sum_\varepsilon\mathbb E_\varepsilon\|\widehat f-f_\varepsilon\|_2^2
\ge ma^2/4
=\frac14\min(\sigma_m^2,\sigma^2 m/(16N)).
$$

故至少为 $1/64$ 倍的 $\min(\sigma_m^2,\sigma^2m/N)$。这里仅从输出的 Fourier 系数判符号，未要求输出线性依赖观测，也未要求输出属于所选 Fourier 空间，因而非线性恢复同样受到该下界约束。

</div>

<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

记 $R=N/\sigma^2$。对 $\boldsymbol r=(1,1,2)$，$s=1,\nu=2$，故平衡截断维数为 $m\asymp R^{1/3}(1+\log R)^{2/3}$。噪声风险和截断风险同时为

$$
R^{-2/3}(1+\log R)^{2/3},
$$

因此最优均方根误差为 $R^{-1/3}(1+\log R)^{1/3}$。对 $\boldsymbol r=(2,3)$，$s=2,\nu=1$，故 $m\asymp R^{1/5}$、最优均方风险 $R^{-4/5}$、均方根误差 $R^{-2/5}$，没有对数因子。两种情形固定正 $\sigma$ 后，所取 $m$ 都具有严格低于 $N$ 的多项式阶，从而充分大 $N$ 时都满足良好 Gram 设计所需的 $N\ge8m\log(2m)$。因此在这些噪声主导渐近区间，章内上界下界实际匹配。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

固定支撑 $\Lambda$ 时，Parseval 将误差平方写成 $\sum_{j\notin\Lambda}|c_j|^2+\sum_{j\in\Lambda}|c_j-a_j|^2$。后一项非负且仅在 $a_j=c_j$ 全部成立时为零，所以固定支撑的最佳系数唯一。选择支撑相当于最大化所选系数的能量；若漏选比某已选系数更大的项，则交换提高能量。因此最优选择是任意前 $N$ 大系数（若非零数少于 $N$ 就选全部非零）。平方可和保证任意正阈值上只有有限项，有非零剩余时其正上确界必达到，依次取最大值即可重排所有非零项；一个仍未出现的非零系数最终会被超过它的有限项耗尽后取到。相等项选择不唯一但能量不变，尾和误差最优。

</div>
<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

记 $A=\sup_{k\ge1}k^{1/p}c_k^*$，则 $c_k^*\le A k^{-1/p}$。由第95.1节以及递减函数的积分上界，
$$
\sigma_N^2\le A^2\sum_{k>N}k^{-2/p}\le A^2\frac{p}{2-p}N^{1-2/p}.
$$
开平方得结论。取 $c_k=k^{-1/p}$，其平方和有限且弱准范数为 $1$。此时尾和同时至少为 $\int_{N+1}^\infty x^{-2/p}dx=p(N+1)^{1-2/p}/(2-p)$。因此 $N^{1/p-1/2}\sigma_N$ 趋于 $\sqrt{p/(2-p)}$，更高指数不可能统一有界，原指数下的常数也不能更小。

</div>
<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

设 $B=\sup N^s\sigma_N$，$p^{-1}=s+1/2$。当 $k\ge2$ 时取 $N=\lfloor k/2\rfloor$，则 $\sigma_N^2\ge(k-N)(c_k^*)^2$，故 $c_k^*\le B N^{-s}/\sqrt{k-N}\le\sqrt2\,3^sB k^{-1/p}$。$k=1$ 由 $c_1^*\le\|f\|$ 控制。反过来第95.2节及 $\|c\|_2^2\le A^2\sum k^{-2/p}$ 控制两项，故等价。对计数刻画，若 $M(t)>0$，则 $c_{M(t)}^*>t$，所以 $tM(t)^{1/p}\le A$。反向固定 $k$ 且 $c_k^*>0$，对 $t<c_k^*$ 有 $M(t)\ge k$，令 $t\uparrow c_k^*$ 得 $k^{1/p}c_k^*\le\sup_t tM(t)^{1/p}$。取上确界即等式。

</div>
<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

在第 $j$ 个坐标若丢弃，误差代价是 $|c_j|^2$；若选择，最佳非零值为 $c_j$（零系数不应选择），总代价是 $\lambda^2$。所以全局目标下界是 $\sum \min(|c_j|^2,\lambda^2)$。取所有 $|c_j|>\lambda$ 的坐标，阈值等号者任选，同时取精确原系数，就达到下界。因为 $\sum|c_j|^2<\infty$，$\lambda>0$ 时有 $|c_j|\ge\lambda$ 的数量有限，故达成有限基展开。阈值等号的非零系数保留或丢弃代价相同，其余坐标决策唯一。

</div>
<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

令 $c_k=1/(\sqrt k\log k)$（$k\ge2$）且 $c_1=c_2$。递减且平方可和，因为积分 $\int_2^\infty dx/(x(\log x)^2)=1/\log2$。对 $N\ge2$，
$$
\frac1{\log(N+1)}\le\sigma_N^2=\sum_{k>N}\frac1{k(\log k)^2}\le\frac1{\log N},
$$
故 $\sigma_N\sim(\log N)^{-1/2}$，任何正幂 $N^s\sigma_N$ 都无界。又设 $U$ 是固定有限维子空间，正交规范基为 $(u_i)_{i=1}^r$。投影 $P_U$ 满足 $\sum_j\|P_Ue_j\|^2=\sum_{i=1}^r\sum_j|\langle e_j,u_i\rangle|^2=r$，因此 $\|P_Ue_j\|\to0$。从 $\operatorname{dist}(e_j,U)^2=1-\|P_Ue_j\|^2$ 得其上确界为 $1$，而各 $e_j$ 最佳一项误差均为零。

</div>

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

$h_{jk}$ 在长度 $2^{-j}$ 上取绝对值 $2^{j/2}$，平方范数为 $1$，且左右等长异号积分为零。两个二进区间不交或嵌套；嵌套时粗 Haar 在细区间上常值，细 Haar 积分零，所以正交。到第 $J-1$ 层连常数一共 $2^J$ 项，均在深度 $J$ 的阶梯空间，而该空间维数也是 $2^J$，因此是基。所有深度阶梯空间的并可一致逼近连续函数，连续函数在 $L^2$ 稠密，故完备。对左右半段配对得
$$
|c_{jk}|\le2^{j/2}2^{-j-1}V_{\bar I_{jk}}(f)=2^{-j/2-1}V_{\bar I_{jk}}(f).
$$
将局部变差相加并用全区间变差控制，即 $\sum_k|c_{jk}|\le2^{-j/2-1}V(f)$。

</div>
<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

每层最多 $2^j$ 项，且大于 $t$ 的项数不超过层绝对和除以 $t$。由上一题 $M_j(t)\le\min(2^j,V2^{-j/2}/(2t))$。若 $t\ge V$ 则 $M=0$；若 $0<t<V$ 取 $L=\lfloor\log_2((V/t)^{2/3})\rfloor$。前 $L+1$ 层计数至多 $2^{L+1}\le2(V/t)^{2/3}$，其余层至多 $V\,2^{-(L+1)/2}/(2t(1-2^{-1/2}))\le(V/t)^{2/3}/(2(1-2^{-1/2}))$。所以弱 $\ell^{2/3}$ 准范数至多 $C_0^{3/2}V$（第95章计数等式）。由 Stechkin，$\sigma_N\le C V N^{-1}$，因为 $1/(2/3)-1/2=1$；零均值令常数系数为零。

</div>
<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

$f(x)-f(x+2^{-j-1})=-2^{-j-1}$，左半段长度又为 $2^{-j-1}$，所以每个 $c_{jk}=2^{j/2}(-2^{-2j-2})=-2^{-3j/2-2}$。同一层绝对值一致、跨层下降。$N=2^J-1$ 时前 $J$ 层正好保留，故
$$
\sigma_N^2=2^{-4}\sum_{j=J}^\infty 2^{-2j}=\frac1{12}\,2^{-2J},
\qquad\sigma_N=\frac1{\sqrt{12}(N+1)} .
$$
对一般 $N$ 选择最小 $J$ 使 $2^J-1\ge N$，于是 $2^J<2(N+1)$，单调性得 $\sigma_N\ge1/(2\sqrt{12}(N+1))$。固定此 $f$ 已提供有界变差单位球的匹配下界阶。

</div>
<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

将区间分成 $N$ 段等长度的小区间，在 $I$ 上用平均值 $\bar f_I$。任意 $x,y\in I$ 有 $|f(x)-f(y)|\le V_{\bar I}(f)$，对 $y$ 积分平均给 $|f(x)-\bar f_I|\le V_{\bar I}(f)$。故全域平方误差
$$
\sum_I\int_I |f(x)-\bar f_I|^2 dx
\le N^{-1}\sum_I V_{\bar I}(f)^2\le N^{-1}V(f)^2.
$$
开平方即所需误差。所有阶梯逼近均属于事先固定的 $N$ 维空间，故按 Kolmogorov 宽度定义取该空间就有 $d_N\le N^{-1/2}$。

</div>
<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

设 $U$ 任意 $\dim U\le N$，$P_*$ 为常数投影，$U_0=(I-P_*)U$。对零均值 $f$，$\|f-(I-P_*)u\|\le\|f-u\|$，故 $U_0$ 的最坏误差不超过 $D$。令 $M=2N+2$，取 $S_j=1_{[0,j/M)}-j/M$（$S_M=0$），均值零且变差至多 $1$。用 $P_0$ 表示 $U_0$ 投影，令 $e_j=\sqrt M\,1_{[(j-1)/M,j/M)}$，$w_j=e_j-M^{-1/2}1=\sqrt M(S_j-S_{j-1})$。由三角不等式 $\|(I-P_0)w_j\|\le2\sqrt M D$。又 $P_0w_j=P_0e_j$，$\sum_j\|w_j\|^2=M-1$，由 Bessel $\sum_j\|P_0e_j\|^2\le N$。求和得 $4M^2D^2\ge M-1-N=N+1$，故 $D\ge1/(4\sqrt{N+1})$。若把未中心化的正交增量用 $U+\operatorname{span}\{1\}$ 投影，维数至多 $N+1$ 而不是 $N$；使用中心化增量则必须相应扣除总能量中一个常数方向，故不能将两种计数混用。

</div>

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

对 $I$ 内任意 $x,y$，$|f(x)-f(y)|\le V_I(f)$。于是 $|f(x)-\bar f_I|\le |I|^{-1}\int_I|f(x)-f(y)|dy\le V_I(f)$，平方积分得 $\|f-\bar f_I\|_{L^2(I)}^2\le |I|V_I(f)^2=e(I)^2$。叶区间内部不交覆盖全域（端点零测），平方误差可逐叶相加，因此 $\|f-P_\mathcal T f\|^2\le\sum_{I\text{ 叶}} e(I)^2$。

</div>
<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

第 $j$ 层 $e(I)\le 2^{-j/2}V$，当 $j$ 足够大时此上界小于阈值，故不再有细分。内部节点数 $B_j\le2^j$；每个被选节点 $V_I>\epsilon 2^{j/2}$，同层变差和不超过 $V$，所以 $B_j\le(V/\epsilon)2^{-j/2}$。若 $\epsilon\ge V$ 根即停止；否则设 $L=\lfloor\log_2((V/\epsilon)^{2/3})\rfloor$，低层计数至多 $2^{L+1}\le2(V/\epsilon)^{2/3}$，高层至多 $(V/\epsilon)2^{-(L+1)/2}/(1-2^{-1/2})\le(V/\epsilon)^{2/3}/(1-2^{-1/2})$。相加给 $B\le C_0(V/\epsilon)^{2/3}$。每次细分将一个叶变为两个，总内部节点数增加一且叶数增加一；初始 $B=0,M=1$，故 $M=B+1$，全部节点数 $2M-1$。

</div>
<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

若 $N\ge2,V>0$，取 $\epsilon=V(C_0/(N-1))^{3/2}$。根停止时叶数一，否则计数界给 $B\le N-1$，故最多 $N$ 叶。局部证书合并得 $\|f-P_\mathcal T f\|\le\sqrt N\epsilon\le 2^{3/2}C_0^{3/2}V/N$；$N=1$ 用根，$V=0$ 恒定，皆成立。下界选 $f(x)=x$（$V=1$），在长度 $h_i$ 的区间最佳常数为中点值，残差平方积分 $h_i^3/12$。任意分割 $M\le N$ 段，$\sum h_i=1$，Jensen 给 $\sum_i h_i^3\ge M^{-2}\ge N^{-2}$，所以误差至少 $1/(\sqrt{12}N)$，即使允许非二进分割也一样。

</div>
<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

若把待细分区间 $I$ 分两半，左右平均分别是 $A_-,A_+$，旧平均为 $(A_-+A_+)/2$。于是新旧差为 $(A_--A_+)/2(1_{I^-}-1_{I^+})=\langle f,h_I\rangle h_I$，因为 $\langle f,h_I\rangle=|I|^{1/2}(A_--A_+)/2$。从根开始把全部变化求和得 $P_\mathcal T f=\bar f+\sum_{I\text{ 内部}}\langle f,h_I\rangle h_I$。对于非二进跳点的 $1_{[0,a)}$，每次只细分含跳点的一个叶，$J$ 次后叶数 $J+1$，最后含跳点区间长度 $2^{-J}$。若该段中取一的比例为 $p$，平均为 $p$，误差平方为 $2^{-J}[p(1-p)^2+(1-p)p^2]=2^{-J}p(1-p)\le 2^{-J}/4$。其余叶误差为零，因此整体误差小于等于 $2^{-J/2}/2$。

</div>
<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

$\widehat V_I\ge V_I$，所以用 $\widehat e(I)=|I|^{1/2}\widehat V_I$ 的误差证书仍然可靠。若第 $j$ 层 $\sum_I\widehat V_I\le CV$，则每个上界也不超过 $CV$，从而算法有限终止，且 $B_j\le\min(2^j,(CV/\epsilon)2^{-j/2})$。复用第二、三题的计数和阈值选择（将 $V$ 替换为 $CV$），得到不超过 $N$ 叶、误差 $O(CV/N)$。仅有有限点值则无法精确确定局部变差：任选未采样开子区间 $(c,d)$，在其中加入一个在 $c,d$ 为零、中点高度 $A>0$ 的三角帐篷函数。它在所有已采样点为零，而自身变差为 $2A$，与零函数相比数据完全相同但变差可不同。即使限制全域变差上限也只能取允许范围内的不同 $A$，不能据数据识别真实局部变差。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

令 $g=f'$ 的 BV 代表元，$s_I=h^{-1}\int_a^b g$ 为插值斜率。对几乎每个 $t$，$|g(t)-s_I|\le h^{-1}\int_a^b|g(t)-g(y)|dy\le V_I(g)$。由于绝对连续，
$$
f(x)-\ell_I(x)=\int_a^x(g(t)-s_I)dt=-\int_x^b(g(t)-s_I)dt.
$$
取两式较小上界即 $\min(x-a,b-x)V_I(g)$。平方积分为 $V_I(g)^2\,2\int_0^{h/2}t^2dt=h^3V_I(g)^2/12$。公共节点上的插值都取同一 $f$ 值，故拼接连续，平方误差逐段相加即得全树证书。

</div>
<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

第 $j$ 层指标 $\le W2^{-\alpha j}$，所以一定有限终止；若 $\epsilon\ge W$，根已符合。否则内部节点计数 $B_j\le2^j$，且每个被细分区间满足 $V_I>\epsilon 2^{\alpha j}$，故同层变差和界给 $B_j\le(W/\epsilon)2^{-\alpha j}$。令 $L=\lfloor\log_2((W/\epsilon)^{1/(1+\alpha)})\rfloor$，前若干层计数 $<2^{L+1}\le 2(W/\epsilon)^{1/(1+\alpha)}$，以后层之和 $\le(W/\epsilon)2^{-\alpha(L+1)}/(1-2^{-\alpha})\le (W/\epsilon)^{1/(1+\alpha)}/(1-2^{-\alpha})$。合计得到 $B\le C_\alpha(W/\epsilon)^{1/(1+\alpha)}$。叶数仍为 $B+1$。

</div>
<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

$\alpha=3/2$ 给 $1/(1+\alpha)=2/5$。令 $\epsilon=W(C_{3/2}/(N-1))^{5/2}$；非根停止时计数给 $B\le N-1$，故至多 $N$ 叶，根停止亦如此。局部平方证书给全域误差不超过 $\epsilon\sqrt{N/12}\le2^{5/2}C_{3/2}^{5/2}W/(\sqrt{12}N^2)$。$W=0$ 时精确，$N=1$ 直接用根。对均匀 $N$ 段，平方误差上界为 $\frac1{12}N^{-3}\sum_I V_I^2\le\frac1{12}N^{-3}W^2$，相应直接误差证书为 $WN^{-3/2}/\sqrt{12}$，慢于自适应证明中的 $N^{-2}$ 阶。

</div>
<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

在 $[a,a+h]$ 以 $t=x-a$，$f=t^2/2+at+a^2/2$。后两项仿射，因此最佳残差来自前项。令 $p(t)=t^2-ht+h^2/6$，求积分 $\int_0^h p=h^3(1/3-1/2+1/6)=0$、$\int_0^h tp=h^4(1/4-1/3+1/12)=0$，故 $p/2$ 为投影到仿射空间的正交残差。平方积分为
$$
h^5\frac14\int_0^1(y^4-2y^3+\tfrac43y^2-\tfrac13y+1/36)dy
=\frac{h^5}{720}.
$$
所有至多 $N$ 段分割的误差平方至少 $\sum_i h_i^5/720\ge N^{-4}/720$，因为 $\sum_i h_i=1$、$M\le N$，凸性给 $\sum h_i^5\ge M^{-4}$。端点插值残差为 $(t^2-ht)/2$，平方积分 $h^5/4(1/5-1/2+1/3)=h^5/120$。均匀 $h=1/N$ 求和得 $N^{-4}/120$，开根为 $N^{-2}/\sqrt{120}$。

</div>
<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

单折点函数在不含折点的各区间仿射，端点插值准确。每次只细分含折点的一叶，$J$ 次后有 $J+1$ 叶，最终误差只在长度 $2^{-J}$ 的那段，而导数变差在该区间为 $1$。局部证书给误差 $\le (2^{-J})^{3/2}/\sqrt{12}$；若折点是某个网格节点，则分段准确。一般函数的端点值不能认证导数变差：例如在两个相邻采样点之间插入一个非零光滑紧支撑 bump，保证所有已知采样值均不变，其导数有界变差却不为常值；将 bump 放大则导数变差增大。于是相同点值可能对应不同导数变差，需要独立的局部上界信息才能使用证书。

</div>

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

测度 $d\nu=x\,d\mu$ 同样在所有内部开区间有正质量，所以第12章的规则适用。定义 $G(z)=\int(1-zx)^{-1}d\nu$、$\widehat R_n$ 为它的高斯逼近。核分解 $1/(1-zx)=1+zx/(1-zx)$ 给 $F(z)=M+zG(z)$。第12章的两个误差公式在 $z=-s<0$ 分别严格给 $R_n(-s)<F(-s)$ 及 $\widehat R_n(-s)<G(-s)$，因 $-s<0$，乘负数并加 $M$ 后得 $S_n(-s)=M-s\widehat R_n(-s)>M-sG(-s)=F(-s)$。

</div>
<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

设 $y_i\in(0,1),a_i>0$ 是 $\nu$ 的节点和权；定义 $B_i=a_i/y_i>0$、$B_0=M-\sum_iB_i$。任意 $\deg r\le2n$，写 $r(x)=r(0)+xv(x)$，$\deg v\le2n-1$。则
$$
\int r\,d\mu=Mr(0)+\int v\,d\nu=Mr(0)+\sum_i a_i v(y_i)=B_0r(0)+\sum_iB_i r(y_i).
$$
取 $r=q_n^2/q_n(0)^2$，其节点值仅端点零为一，其余为零，故 $B_0=\int q_n^2/q_n(0)^2\,d\mu>0$，因为 $q_n$ 非零且 $q_n(0)\ne0$。若还能精确积分所有 $\deg r\le2n+1$，取 $r=xq_n(x)^2$，全部节点值为零，但在某内部开区间中严格正，积分正，矛盾。故恰为 $2n$。

</div>
<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

由 $S_n=M+z\widehat R_n$，分母 $\widehat Q_n=z^nq_n(1/z)$ 次数 $n$、零点归一化值一，分子次数至多 $n$。$G-\widehat R_n$ 在零有至少 $2n$ 阶零点，故 $F-S_n=z(G-\widehat R_n)$ 在零至少 $2n+1$ 阶，满足对角 $[n/n]$ 定义。节点分式权 $a_i/y_i>0$，故其 $n$ 个单极点不消失。应用第12章的误差式于 $\nu$ 得
$$
F(z)-S_n(z)=z^{2n+1}\widehat Q_n(z)^{-2}\int\frac{xq_n(x)^2}{1-zx}d\mu .
$$
在任意实 $z<1$ 非零处，积分严格正、分母平方正，所以误差符号由奇数幂 $z^{2n+1}$ 决定。对 $z<0$ 严格负，而 $0<z<1$ 严格正。

</div>
<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

高斯误差在零的首项是 $h_nz^{2n}$，其中 $h_n=\int p_n^2d\mu$，而 Radau 误差是 $O(z^{2n+1})$。两式相减给 $S_n-R_n=h_nz^{2n}+O(z^{2n+1})$。通同分母 $Q_n\widehat Q_n$ 后，分子次数至多 $2n$，且分母常数项为一，因而分子必须恰等 $h_nz^{2n}$。于是当 $s>0$，夹宽为 $h_ns^{2n}/(Q_n(-s)\widehat Q_n(-s))$，上下界分别为 $h_ns^{2n}/(1+s)^{2n}$、$h_ns^{2n}$，由各节点在 $[0,1]$ 得到。由于 $F(-s)$ 严格居于 $R_n,S_n$ 之间，取中点的绝对误差至多该实际夹宽的一半，即无需原积分值的事后证书。

</div>
<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

对 $d\mu=dx$，$n=1$ 的节点为 $\int x\,d\mu/M=1/2$，而 $\nu$ 的节点为 $(\int x^2dx)/(\int xdx)=2/3$，其质量是 $1/2$。所以 $R_1(-2)=1/(1+1)=1/2$，$S_1(-2)=1-1/(1+4/3)=4/7$。夹宽 $4/7-1/2=1/14$，中点为 $15/28$。真实积分 $\log3/2$ 的中点绝对误差不超过 $1/28$；无需先算对数即可得严格夹逼 $1/2<\log3/2<4/7$。

</div>

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

写 $w=1+sx,\ f=1/w$，直接配平方得 $F(-s)-J_\mu(p)=\int w(f-p)^2d\mu=\int(1-wp)^2/w\,d\mu$。当 $\deg p\le n-1$，$p$ 和 $wp^2$ 次数分别不超过 $n-1,2n-1$，皆由 $n$ 节点高斯规则精确积分，故 $J_\mu(p)=\sum_iW_i(2p(x_i)-w(x_i)p(x_i)^2)$。所有节点值均可独立由低次 Lagrange 多项式取到。对每个节点值 $c$，严格凹二次式 $2c-w(x_i)c^2$ 的唯一最大点为 $c=1/w(x_i)$，其值为 $1/w(x_i)$。正权相加给整个最大值 $\sum_i W_i/w(x_i)=R_n(-s)$，等价于误差的最小残差平方积分。

</div>
<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

变分最大值因空间嵌套非减。若 $R_n=R_{n+1}$，则旧空间的最大化多项式 $p_n^*$ 也是 $\mathcal P_n$ 上最大点，对每个 $r\in\mathcal P_n$ 的方向导数零，得 $\int(1-wp_n^*)r\,d\mu=0$。可取 $r=1-wp_n^*$ 因其次数不超过 $n$，于是残差平方积分为零。测度的支撑条件迫使多项式恒零，但其在 $x=-1/s$ 取一，矛盾。因此严格递增。对 $\nu=x\mu$ 相同论证给 $\widehat R_n$ 严格递增，再由 $S_n=M-s\widehat R_n$ 得上界严格递减。对原空间的最优点，取方向 $r$ 遍历 $\mathcal P_{n-1}$ 已足够证明残差与低次多项式正交；次数不超过 $n$。因为它在 $-1/s$ 非零，残差不恒零，所以次数必须恰 $n$，为首一正交多项式 $p_n$ 的常数倍。由归一化在 $-1/s$ 值一，得 $1-wp_n^*=p_n(x)/p_n(-1/s)$。

</div>
<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

次数至多 $n$ 的残差恰满足 $e(-1/s)=1$，因为反向 $1-e$ 可整除 $w=1+sx$，商次数至多 $n-1$。候选 $e_n=T_n(2x-1)/T_n(-1-2/s)$ 满足此约束且一致范数为 $\delta_n=1/|T_n(-1-2/s)|$。交错点 $x_j=(1+\cos(j\pi/n))/2$ 上 $e_n$ 的值交错 $\pm\delta_n$。若另一候选 $e$ 范数严格小于 $\delta_n$，则差 $e_n-e$ 在这些点上严格交错变号，相邻点间产生 $n$ 个不同零点。它在区间外的 $-1/s$ 也取零，总至少 $n+1$ 个不同零点；但差为非零且次数至多 $n$，矛盾。因此候选达到最小一致残差范数。

</div>
<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

记 $a=1+2/s$、$b=a+\sqrt{a^2-1}$. 因 $b+b^{-1}=2a$，数列 $(b^n+b^{-n})/2$ 满足 Chebyshev 递推和初值，故等于 $T_n(a)$。代入 $a$ 并约分，
$$
\rho=b^{-1}=\frac{s+2-2\sqrt{1+s}}{s}=\frac{\sqrt{1+s}-1}{\sqrt{1+s}+1}.
$$
因此 $\delta_n=2\rho^n/(1+\rho^{2n})$。将 Chebyshev 残差代入 $\mu$ 的平方积分最小值式，得 $F-R_n\le\delta_n^2F$；同样应用于 $\nu$ 得 $G-\widehat R_n\le\delta_n^2G$。在 $-s$ 处，$S_n-F=s(G-\widehat R_n)\le\delta_n^2(M-F)$。求和得夹宽 $\le M\delta_n^2\le4M\rho^{2n}$。中点误差最多夹宽一半，真实值 $F(-s)\ge M/(1+s)$，两者相除即相对误差 $\le(1+s)\delta_n^2/2$。

</div>
<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

$s=3$ 时 $\sqrt{1+s}=2$，所以 $\rho=(2-1)/(2+1)=1/3$。要求简单上界 $4/3^{2n}\le 10^{-6}$，等价于 $3^{2n}\ge4\,000\,000$。整数比较给
$$
3^{12}=531441<4\,000\,000,\qquad
3^{14}=4782969>4\,000\,000.
$$
故最小足够整数 $n=7$，保证夹宽不超过 $4/4782969<10^{-6}$，且中点绝对误差不超过 $2/4782969$。这里的最小性针对给定的简单上界证书，而非声称对某个指定测度 $n=6$ 的实际夹宽一定超过目标。

</div>

## 第一百零一章

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

若 $P$ 非零且实轴非负，次数偶、首项系数正，所有实零点必须偶重（不然零点两侧异号），非实根成共轭对。取复多项式 $Q$ 的每个实根重数为其一半、每个非实共轭根对只取一边且保留重数、首项系数为 $P$ 首项系数的正平方根，就有 $P(t)=Q(t)\overline{Q(t)}$ 对实 $t$ 成立，$\deg Q=\deg P/2$。若另有 $P(-t)=P(t)$，写 $Q(t)=A(t^2)+tB(t^2)$，则
$$
P(t)=\tfrac12(|A(t^2)+tB(t^2)|^2+|A(t^2)-tB(t^2)|^2)
=|A(t^2)|^2+t^2|B(t^2)|^2.
$$
交叉项在平均中恰相消。复模平方可以分解为实部与虚部平方和，故得实平方和表示。

</div>
<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

偶截断 $2n$ 时设 $P(t)=(1+t^2)^{2n}p(t^2/(1+t^2))$，为非负偶多项式，次数 $\le4n$。上一题使 $P=|A(t^2)|^2+t^2|B(t^2)|^2$，$\deg A\le n,\deg B\le n-1$（平方模分解中的 $Q$ 次数 $\le2n$）。令 $t^2=x/(1-x)$ 后乘回 $(1-x)^{2n}$，得
$$
p=\left|(1-x)^nA(x/(1-x))\right|^2+x(1-x)\left|(1-x)^{n-1}B(x/(1-x))\right|^2 .
$$
括号内皆多项式，次数分别不超过 $n,n-1$；分实虚部得到平方和，并由多项式恒等延至 $x=1$。$n=0$ 仅有非负常数。奇截断 $2n+1$ 时，取指数 $2n+1$，平方模 $Q$ 次数 $\le2n+1$，故 $A,B$ 次数均 $\le n$。代回得到 $(1-x)|(1-x)^nA(x/(1-x))|^2+x|(1-x)^nB(x/(1-x))|^2$，再分实虚部即所求。反向显然非负。

</div>
<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

有表示测度则 $L_m(p)=\int p\,d\mu\ge0$ 对每个非负 $p$。反之，先有 $m_0=L_m(1)\ge0$。若 $m_0=0$，对任意 $p$ 利用 $\|p\|_\infty\pm p\ge0$ 得 $|L_m(p)|\le m_0\|p\|_\infty=0$，故全矩零，由零测度表示。若 $m_0>0$，取 $z=(m_1,\ldots,m_N)/m_0$，$C$ 为曲线 $(x,\ldots,x^N)$（$x\in[0,1]$）的凸包，Carathéodory 定理使之为有限单纯形与紧区间乘积的连续像而紧。若 $z\notin C$，严格分离给 $c\cdot z>M=\max_{x\in[0,1]}\sum_{j=1}^N c_jx^j$，但是 $p(x)=M-\sum c_jx^j\ge0$ 而 $L_m(p)=m_0(M-c\cdot z)<0$，矛盾。故 $z$ 为至多 $N+1$ 个曲线点的凸组合，乘 $m_0$ 作为相应原子权得到表示测度。$N=0$ 仅需任选一个单位区间点分配质量 $m_0$。

</div>
<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

对偶阶 $N=2n$，令 $A(x)=\sum_{i=0}^n a_i x^i$，$B(x)=\sum_{i=0}^{n-1} b_i x^i$。则 $L_m(A^2)=a^TH_na$；$L_m(x(1-x)B^2)=b^TJ_{n-1}b$，其中 $H_n=(m_{i+j})$，$J_{n-1}=(m_{i+j+1}-m_{i+j+2})$。这两矩阵半正定与上一题的非负多项式泛函非负条件等价，因所有非负多项式都具有这些项的平方和形式。奇阶同理得到 $K_n=(m_{i+j+1}),L_n=(m_{i+j}-m_{i+j+1})$ 的半正定条件。对 $N=3$，$n=1$，明确为
$$
\begin{pmatrix}m_1&m_2\\m_2&m_3\end{pmatrix}\succeq0,\qquad
\begin{pmatrix}m_0-m_1&m_1-m_2\\m_1-m_2&m_2-m_3\end{pmatrix}\succeq0.
$$
两者同时成立既必要又充分。

</div>
<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

当 $m_0=1$、$N=2$，判据等价 $m_1^2\le m_2\le m_1$。第一组 $1/9\le1/6\le1/3$，可行；第二组 $1/12<1/9$，不可行，因违反方差非负；第三组 $m_2=m_1=1/3$，可行且 $\int x(1-x)d\mu=m_1-m_2=0$，非负被积式在内部为正，故支撑只能在端点。总质量一、第一矩 $1/3$，唯一测度为 $(2/3)\delta_0+(1/3)\delta_1$。

</div>

## 第一百零二章

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

令 $\mu_R=(1-x)\mu$，其 $n$ 点高斯节点 $r_i\in(0,1)$、权 $b_i>0$，首一正交多项式 $p_R$。定义 $B_i=b_i/(1-r_i)>0$、$B_1^*=M-\sum B_i$。任意 $\deg P\le2n$ 写 $P=P(1)+(1-x)V$，$\deg V\le2n-1$，所以
$$
\int P\,d\mu=MP(1)+\int V\,d\mu_R
=MP(1)+\sum b_iV(r_i)
=B_1^*P(1)+\sum B_iP(r_i).
$$
取 $P=p_R(x)^2/p_R(1)^2$（$p_R(1)\ne0$），右端仅留 $B_1^*$，而左端严格正，故端点权也正。取 $P=x^j$ 对 $0\le j\le2n$，证得该离散测度重现全部偶阶矩。

</div>
<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

在 $x=1/z$，由 $Q_L(z)=z^np_L(1/z)$，$U$ 的分子 $1-z^{2n+1}(1/z)p_L(1/z)^2/Q_L^2=0$。同理 $L$ 的分子为 $1+z^{2n+1}(1-1/z)z^{-2n}/(1-z)=1+(z-1)/(1-z)=0$。两分子次数至多 $2n+1$，所以被 $1-zx$ 整除后为次数至多 $2n$ 的多项式。对 $z<0$，$1-zx>0,1-z>0,-z^{2n+1}>0$，两包络差
$$
U-k_z=\frac{-z^{2n+1}x p_L(x)^2}{Q_L^2(1-zx)},\qquad
k_z-L=\frac{-z^{2n+1}(1-x)p_R(x)^2}{(1-z)Q_R^2(1-zx)}
$$
皆非负。第一个恰在 $0$ 或任意 $p_L$ 根处为零，第二个恰在 $1$ 或任意 $p_R$ 根处为零，因为其它因子严格正。

</div>
<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

对于任何与 $m_0,\ldots,m_{2n}$ 相容的正测度 $\nu$，多项式 $L,U$ 的积分只由矩表决定。由上题包络得 $\int Ld\nu\le F_\nu(z)\le\int Ud\nu$。两端分别用同矩的 $\nu_R,\nu_L$ 积分，并利用它们的支撑为相应零差集合，得 $\int Ld\nu=F_{\nu_R}(z)$、$\int Ud\nu=F_{\nu_L}(z)$；因 $\nu_R,\nu_L$ 本身相容，确为可达到的极小与极大。如果上界等号成立，非负差 $U-k_z$ 积分零，故测度集中于其零点集（每个 $\{U-k_z\ge1/j\}$ 质量零）；$n+1$ 个不同节点上各权由前 $n+1$ 个矩的 Vandermonde 方程唯一确定，故为 $\nu_L$。下界同理。节点与权都只由矩表构造，不随 $s>0$ 改变，故对所有负实轴目标参数同时给唯一极值。

</div>
<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

$\mu_L$ 质量 $m_1=1/2$、第一矩 $m_2=1/3$，一节点 $l=2/3$，高斯权 $1/2$。故左侧内部权 $(1/2)/(2/3)=3/4$、端点零权 $1/4$，$\nu_L=\delta_0/4+3\delta_{2/3}/4$。$\mu_R$ 质量 $m_0-m_1=1/2$、第一矩 $m_1-m_2=1/6$，节点 $r=1/3$，内部 Radau 权 $(1/2)/(1-1/3)=3/4$，端点一权 $1/4$，故 $\nu_R=3\delta_{1/3}/4+\delta_1/4$。在 $s=1$ 时，
$$
F_{\nu_R}(-1)=\frac{3/4}{1+1/3}+\frac{1/4}{2}=\frac{11}{16},\qquad
F_{\nu_L}(-1)=\frac14+\frac{3/4}{1+2/3}=\frac7{10}.
$$
因两端确有相容测度取到，这是精确允许区间 $[11/16,7/10]$；所有中间值亦可对两极值测度取凸组合达到（矩约束线性、核积分线性）。

</div>
<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

若 $P_-\le k_{-s}\le P_+$ 在 $[0,1]$ 成立，正测度积分给 $\sum c_j^-m_j\le F_\nu(-s)\le\sum c_j^+m_j$。因各矩误差 $|m_j-\widetilde m_j|\le\epsilon_j$，三角不等式给 $\big|\sum c_j(m_j-\widetilde m_j)\big|\le\sum |c_j|\epsilon_j$，代入上下端恰得所述安全证书。因 $1+sx>0$，两包络等价于 $1-(1+sx)P_-\ge0$ 与 $(1+sx)P_+-1\ge0$。其次数不超过 $2n+1$，上一章表示定理使各非负多项式等价于 $xv_n^TAv_n+(1-x)v_n^TBv_n$，$A,B\succeq0$。必要性因平方和可将各系数向量外积相加，充分性因半正定矩阵可因子分解成平方和。系数匹配是线性等式，再为各系数设 $u_j\ge c_j,\ u_j\ge-c_j$ 便在下界中扣除 $\sum u_j\epsilon_j$、上界中加上之，分别得到可优化的线性目标及半正定可行域。任意这样的可行点就给安全区间，不要求求解器已经证明最优或带噪矩已找到某个相容测度。

</div>

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

令 $n-1$ 节点规则对 $d\rho=x(1-x)d\mu$ 的内部节点 $\ell_i$、正权 $b_i$ 精确至 $2n-3$ 次。置 $B_i=b_i/[\ell_i(1-\ell_i)]>0$；匹配质量和一阶矩给
$$
B_0^*=m_0-m_1-\sum_i(1-\ell_i)B_i,\quad B_1^*=m_1-\sum_i\ell_iB_i.
$$
对 $\deg r\le2n-1$，减去端点线性插值后可除以 $x(1-x)$，商次数至多 $2n-3$，故该规则精确积分剩余项及插值项。取 $r_0=(1-x)q_{n-1}^2/q_{n-1}(0)^2$，它仅在左端节点取一，其余节点都为零，因此 $B_0^*=\int r_0d\mu>0$。同理用 $r_1=xq_{n-1}^2/q_{n-1}(1)^2$ 得 $B_1^*>0$。若 $n=1$，无内点，$q_0=1$，规则即 $B_0^*=m_0-m_1$、$B_1^*=m_1$，二者均正且精确至一次。

</div>

<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

记 $P=z^np_n(1/z)$、$Q=z^{n-1}q_{n-1}(1/z)$；$z<0$ 时反转值非零。由于 $p_n(1/z)^2=P^2/z^{2n}$，分子 $1-z^{2n}p_n^2/P^2$ 被 $1-zx$ 整除，商 $L$ 次数至多 $2n-1$。其与核的差为
$$
k_z-L=\frac{z^{2n}p_n^2}{P^2(1-zx)}\ge0.
$$
令 $H=x(1-x)q_{n-1}^2$，则 $H(1/z)=(z-1)Q^2/z^{2n}<0$。取 $C=1/H(1/z)<0$ 使 $1-CH$ 可被 $1-zx$ 整除，同样得次数至多 $2n-1$ 的商 $U$。在 $[0,1]$ 上 $H\ge0$，故
$$
U-k_z=\frac{-CH}{1-zx}\ge0.
$$
等号集合分别是 Gauss 节点和两个端点加 Lobatto 内部节点。

</div>

<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

$L,U$ 是次数至多 $2n-1$ 的多项式，故其积分仅由共同矩表决定。Gauss 测度 $\nu_G$ 集中于 $L=k_z$ 的点，Lobatto 测度 $\nu_B$ 集中于 $U=k_z$ 的点，故对任意相容 $\nu$，
$$
F_{\nu_G}(z)=\int L\,d\nu\le F_\nu(z)\le\int U\,d\nu=F_{\nu_B}(z).
$$
两端均由相容测度达到。若左侧等号成立，$\int(k_z-L)d\nu=0$ 强迫 $\nu$ 集中在 $p_n$ 的 $n$ 个根；已知 $m_0,\dots,m_{n-1}$ 使对应 Vandermonde 线性方程唯一，故 $\nu=\nu_G$。右侧同理，节点数 $n+1$，已知至 $m_n$ 已足够（$n\le2n-1$）。竞争测度无须构造自己的正交多项式；一致性只需正性及共同矩，因而可包括这些有限支撑的端点规则。

</div>

<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

写 $M=m_0$、$a=m_1/M\in(0,1)$。一个内部 Gauss 节点为 $a$，权 $M$；Lobatto 只含两端，权分别 $M(1-a),Ma$。于是 $s=-z>0$ 时
$$
F_{\nu_G}(-s)=\frac{M}{1+sa},\qquad F_{\nu_B}(-s)=M(1-a)+\frac{Ma}{1+s}.
$$
直接通分给夹宽
$$
F_{\nu_B}(-s)-F_{\nu_G}(-s)=\frac{Ms^2a(1-a)}{(1+s)(1+sa)}>0.
$$
下端测度为 $M\delta_a$，上端为 $M(1-a)\delta_0+Ma\delta_1$，均唯一。

</div>

<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

设 $p_2=x^2+cx+d$，方程 $1/3+c/2+d=0$、$1/4+c/3+d/2=0$ 给 $c=-1,d=1/6$。故节点为 $g_\pm=(1\pm1/\sqrt3)/2$。匹配质量与均值，两权各 $1/2$。加权测度 $\rho$ 的零阶、一阶矩分别 $1/6,1/12$，故 $q_1=x-1/2$，其加权 Gauss 权 $b=1/6$；原 Lobatto 内点权为 $(1/6)/(1/4)=2/3$。匹配质量和均值得端点权各 $1/6$。因此
$$
F_{\nu_G}(-2)=\frac12\left(\frac1{2+1/\sqrt3}+\frac1{2-1/\sqrt3}\right)=\frac6{11},
$$
$$
F_{\nu_B}(-2)=\frac16+\frac13+\frac1{18}=\frac59.
$$
这两个端点与四项矩约束相容，故不是近似而是精确极值。

</div>

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

给定至 $m_{2n-1}$。对 $p=x^n+\sum_i c_ix^i$ 展开平方，得 $\int p^2d\nu=t+2c^Tv+c^THc$，其中 $H_{ij}=m_{i+j}$、$v_i=m_{n+i}$。最小化得到 $c=-H^{-1}v$ 与 $\int p^2d\nu=t-v^TH^{-1}v\ge0$。

对 $q=x^{n-1}+\sum_i d_ix^i$ 展开 $\int x(1-x)q^2d\nu$，得 $m_{2n-1}-t+2d^Tw+d^TKd$，$K_{ij}=m_{i+j+1}-m_{i+j+2}$、$w_i=m_{n+i}-m_{n+i+1}$。最小化得到 $t\le m_{2n-1}-w^TK^{-1}w$，当 $n=1$ 时空二次型按零计算。

最优系数对应两种加权正交多项式，故 Gauss 规则在 $p$ 的根上有支撑，取得下界 $\alpha$；Lobatto 规则在 $x(1-x)q^2$ 的根上有支撑，取得上界 $\beta$。它们有全部已知矩相同，混合 $(1-\lambda)\nu_G+\lambda\nu_B$ 的下一矩为 $(1-\lambda)\alpha+\lambda\beta$，故闭区间全部可行。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

给定至 $m_{2n}$。令 $p_L,p_R$ 为首一 $n$ 次多项式，其低阶系数列 $c,d$。由平方积分非负，
$$
0\le t+2c^Tv_L+c^TH_Lc,\qquad
0\le m_{2n}-t+2d^Tv_R+d^TH_Rd.
$$
其中 $H_L=(m_{i+j+1}),v_L=(m_{n+i+1})$，$H_R=(m_{i+j}-m_{i+j+1}),v_R=(m_{n+i}-m_{n+i+1})$。取最优系数 $-H_L^{-1}v_L,-H_R^{-1}v_R$ 得
$$
v_L^TH_L^{-1}v_L\le t\le m_{2n}-v_R^TH_R^{-1}v_R.
$$
左端 Radau 的全部支撑点为 $0$ 或 $p_L$ 根，即 $xp_L^2=0$ 处，所以第一式取等，得到下一矩下界。右端 Radau 的支撑同理是 $(1-x)p_R^2=0$ 处，获得上界。混合两测度实现每个中间值；零积分强迫对应有限支撑，而矩表决定权重，故端点唯一。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

将未知向量写成 $(u,r)$，直接配方得二次型
$$
(u+rA^{-1}b)^TA(u+rA^{-1}b)+(s-b^TA^{-1}b)r^2.
$$
若 $A$ 正定且 Schur 补非负，两项均非负，矩阵半正定。反之取 $u=-A^{-1}b,r=1$，半正定强迫 Schur 补非负。

计算时令 $A=LL^T$ 为 Cholesky 分解，解 $Ly=b$。因为 $A^{-1}=L^{-T}L^{-1}$，所以 $b^TA^{-1}b=y^Ty$。不需要显式求出逆矩阵。对于本章的双侧界分别执行相应加权矩矩阵的这一计算即可。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

矩阵及列向量为
$$
H=\begin{pmatrix}1&1/2\\1/2&1/3\end{pmatrix},\
v=\begin{pmatrix}1/3\\1/4\end{pmatrix},\
K=(1/6),\quad w=(1/12).
$$
解 $H^{-1}v=(-1/6,1)^T$、$K^{-1}w=1/2$，故
$$
\alpha=-1/18+1/4=7/36,\qquad\beta=1/4-1/24=5/24.
$$
两 Gauss 节点 $g_\pm$ 各满足 $g^2=g-1/6$，因而 $g^4=(2/3)g-5/36$。均值为 $1/2$，所以第四矩为 $1/3-5/36=7/36$。Lobatto 的第四矩为 $1/6+(2/3)(1/2)^4=5/24$。两者均核对了锐界。

</div>

<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

由 Cauchy–Schwarz 及 $x^2\le x$，得到 $m_1^2/M\le m_2\le m_1$。下端的方差为零，即 $\int(x-m_1/M)^2d\nu=0$，故唯一测度为 $M\delta_{m_1/M}$。上端由 $\int x(1-x)d\nu=0$ 强迫支撑在两端，唯一测度为 $(M-m_1)\delta_0+m_1\delta_1$。混合二者给出全部区间。

若 $m_1^2/M<m_2<m_1$，该矩表有满足内部正质量的代表：先减去小量 $\epsilon$ 的均匀测度，剩余质量及前两阶矩分别为 $M-\epsilon,m_1-\epsilon/2,m_2-\epsilon/3$；由各严格不等式的连续性，小 $\epsilon>0$ 下仍严格满足同样的可行条件。对剩余矩表使用上面的两个端点混合，再加回 $\epsilon\,dx$ 即得代表。因而可应用偶阶表结论，并且 $H_L=(m_1),v_L=m_2,H_R=(M-m_1),v_R=m_1-m_2$，得到锐区间
$$
\boxed{\frac{m_2^2}{m_1}\le m_3\le m_2-\frac{(m_1-m_2)^2}{M-m_1}.}
$$
两端分母均严格正。

</div>
