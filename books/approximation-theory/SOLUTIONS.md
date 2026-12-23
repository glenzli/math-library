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
