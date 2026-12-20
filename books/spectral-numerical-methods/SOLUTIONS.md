# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 此时 $m=1$，节点为 $0,2\pi/3,4\pi/3$。由命题 1.3，
$$
c_0(v)=1,\qquad
c_1(v)=\frac{2+e^{-2\pi i/3}}{3}
=\frac12-\frac{\sqrt3}{6}i.
$$
样值为实数，故 $c_{-1}(v)=\overline{c_1(v)}=\frac12+\frac{\sqrt3}{6}i$。把正负频率配对可得
$$
(I_3v)(x)=1+\cos x+\frac{\sqrt3}{3}\sin x,\qquad
(I_3v)'(x)=-\sin x+\frac{\sqrt3}{3}\cos x.
$$
在三个节点依次代入，一阶插值导数向量为
$$
\left(\frac{\sqrt3}{3},-\frac{2\sqrt3}{3},\frac{\sqrt3}{3}\right).
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 频率集合为 $\Lambda_2=\{-2,-1,0,1,2\}$。模 $5$ 时，$3$ 的代表元是 $-2$，$-3$ 的代表元是 $2$，$5$ 与 $-5$ 的代表元都是 $0$。把正弦、余弦拆成指数波，按命题 1.6 归入各代表元，得到
$$
I_5(\cos(3x))=\cos(2x),\qquad
I_5(\sin(3x))=-\sin(2x),\qquad
I_5(\cos(5x))=1.
$$
其中正弦变号，是因为正频率 $3$ 折到了负频率 $-2$。频率 $\pm2$ 则原样保留。于是
$$
I_5 f=1-\sin(2x),\qquad (I_5f)'(0)=-2.
$$
原函数中三个余弦项的导数在零点都为零，只有 $\sin(3x)$ 贡献 $3$，所以 $f'(0)=3$。真实斜率不仅大小不同，符号也与插值斜率相反。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 由命题 1.10，$f'$ 的级数一致收敛，逐项积分得 $\widehat{f'}_\ell=i\ell\,\widehat f_\ell$。它的系数绝对可和，且 $f'$ 连续、周期，因此命题 1.6 可分别用于 $f'$ 和 $f$。再用定义 1.8，所求系数为
$$
\begin{aligned}
c_k(f')-ikc_k(f)
&=\sum_{t\in\mathbb Z}i(k+tN)\widehat f_{k+tN}
  -ik\sum_{t\in\mathbb Z}\widehat f_{k+tN}\\
&=iN\sum_{t\in\mathbb Z}t\,\widehat f_{k+tN}.
\end{aligned}
$$
前两级数都绝对收敛，故可逐项相减。由 $V_m$ 中系数的唯一性（命题 1.3），两种结果相等，当且仅当对每个 $k\in\Lambda_m$，都有 $\sum_{t\in\mathbb Z}t\,\widehat f_{k+tN}=0$。即使只要求两种结果在节点上相等，充要条件也一样，因为两者都在 $V_m$ 中。

例如，取
$$
f(x)=2\cos(Nx)\cos x=\cos((N+1)x)+\cos((N-1)x).
$$
它的频率 $N+1$ 的系数为 $1/2$，所以 $f\notin V_m$。节点上 $\cos(Nx_j)=1$、$\sin(Nx_j)=0$，故 $f(x_j)=2\cos x_j$，且 $f'(x_j)=-2\sin x_j$。因为 $N\ge3$，$2\cos x$ 与 $-2\sin x$ 都在 $V_m$ 中。由命题 1.3，$I_Nf=2\cos x$，$I_N(f')=-2\sin x$，后者正好等于 $(I_N f)'$，且不恒为零。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 对 $\ell\ne0$，在定义 1.4 的积分中分部积分。端点处 $f^{(j)}(\pi)=f^{(j)}(-\pi)$ 对 $0\le j<p$ 成立，因为这些导数都继承了 $f$ 的周期性。又因为 $\ell$ 是整数，$e^{-i\ell\pi}=e^{i\ell\pi}$，所以每次分部积分的边界项都消失。重复 $p$ 次得到
$$
\widehat f_\ell=\frac{\widehat{f^{(p)}}_\ell}{(i\ell)^p},
\qquad
|\widehat f_\ell|\le\frac{\|f^{(p)}\|_\infty}{|\ell|^p}.
$$
对非零整数 $\ell$ 有 $(1+|\ell|)^q\le 2^q|\ell|^q$，而 $p-q\ge2$，所以加权系数的和由收敛的幂级数型数项和 $\sum_{n\ge1}n^{-(p-q)}$ 控制；零频项也有限。命题 1.10 因此适用。将正负频率的上界合并，再用递减函数 $t^{-(p-q)}$ 的积分估计，得
$$
\begin{aligned}
\bigl\|f^{(q)}-(I_N f)^{(q)}\bigr\|_\infty
&\le 4\|f^{(p)}\|_\infty\sum_{n=m+1}^{\infty}n^{-(p-q)}\\
&\le 4\|f^{(p)}\|_\infty\int_m^\infty t^{-(p-q)}\,dt\\
&=\frac{4\|f^{(p)}\|_\infty}{p-q-1}\,m^{-(p-q-1)}.
\end{aligned}
$$

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 题给级数的各项一致地被 $1/(a^2 3^a)$ 控制，所以它一致收敛到连续的 $2\pi$ 周期函数。拆开正弦并逐项积分，得到只有频率 $\pm3^a$ 的系数非零，每对系数的绝对值之和为 $1/(a^2 3^a)$。故
$$
\sum_{\ell\in\mathbb Z}(1+|\ell|)|\widehat f_\ell|
=\sum_{a=1}^{\infty}\frac{1+3^a}{a^2 3^a}
\le 2\sum_{a=1}^{\infty}\frac1{a^2}<\infty.
$$
由命题 1.10，$f'(x)=\sum_{a=1}^\infty a^{-2}\cos(3^a x)$，特别是 $f'(0)=\sum_{a=1}^\infty a^{-2}$。

取 $N=3^J$。对 $a\ge J$，$3^a x_j=2\pi j\,3^{a-J}$，所以相应的正弦项在每个节点都为零。对 $a<J$，频率 $3^a\le3^{J-1}\le(3^J-1)/2=m$，相应的项已经在 $V_m$ 中。由命题 1.3，
$$
(I_N f)(x)=\sum_{a=1}^{J-1}\frac{\sin(3^a x)}{a^2 3^a},
$$
其中 $J=1$ 时右侧为空和。于是
$$
f'(0)-(I_N f)'(0)=\sum_{a=J}^{\infty}\frac1{a^2}
\ge\int_J^\infty\frac{dt}{t^2}=\frac1J.
$$
零点是网格节点，所以最大节点误差在这列网格上也至少为 $1/J$。对任意 $s>0$，将这个下界除以 $N^{-s}=3^{-Js}$，所得 $3^{Js}/J$ 随 $J\to\infty$ 无界。因而没有任何正代数阶能给出所要求的误差上界。

</div>
