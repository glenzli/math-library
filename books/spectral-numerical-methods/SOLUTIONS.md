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

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** $\sin(2x)$ 的周期平均为零，且离散平均也是零（引理 1.2，$5\nmid2$），所以 $\langle f\rangle=\bar f_5=2$。二者均不满足对应的可解条件。去平均后右端为 $\sin(2x)$，它属于 $V_2$ 且只有频率 $\pm2$，所以连续和配点解均为 $\tfrac14\sin(2x)$。配点时没有混叠，也没有截断其真实解的频率。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 对 $f(x)=\cos(Nx)$，$\langle f\rangle=0$，但 $Nx_j=2\pi j$，所以每个样值为 $1$，$\bar f_N=1$。真正的零平均解是 $u(x)=N^{-2}\cos(Nx)$。中心化把所有样值变为零，故 $u_N^{\mathrm C}=0$。中心化右端下的节点残差处处为零；按 $-v''-f$ 定义的原方程残差为 $-\cos(Nx)$，全区间最大绝对值为 $1$。换成正弦后，每个样值为零、无需中心化，配点解仍是零。此时那两种残差分别是节点上的零向量和函数 $-\sin(Nx)$，后者全区间最大绝对值仍为 $1$。正弦例甚至在原右端的节点上也看不出残差。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 两次分部积分得 $|\widehat f_\ell|\le\|f''\|_\infty/\ell^2$（$\ell\ne0$），边界项消失，因为 $f,f'$ 周期且整数频率的指数波在两端相同。这先给出命题 2.1 所需的绝对可和。命题 2.4 的第一项至多为
$$
2\|f''\|_\infty\sum_{\ell=m+1}^{\infty}\ell^{-4}
\le 2\|f''\|_\infty\int_m^\infty t^{-4}\,\mathrm dt
=\frac{2\|f''\|_\infty}{3m^3}.
$$
第二项中 $k_N(\ell)^2\ge1$，所以可把混叠项的上界放宽到 $2\|f''\|_\infty\sum_{\ell=m+1}^{\infty}\ell^{-2}\le 2\|f''\|_\infty/m$。两项相加得所求。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 令 $a_k=c_k(v-z)$。在节点处写出插值展开后，展开模长平方的双重和。离散正交关系使不同频率的交叉项消失，故 $\|v-z\|_{2,N}^2=\sum_{|k|\le m}|a_k|^2$。对配点解差用同样的正交关系，
$$
\|W(v)-W(z)\|_{2,N}^2
=\sum_{0<|k|\le m}\frac{|a_k|^2}{k^4}\le\sum_{|k|\le m}|a_k|^2.
$$
$m\ge1$ 时，只有 $k=\pm1$ 的非零频率权重等于 $1$，所以取等当且仅当 $v-z$ 的离散系数在 $\pm1$ 之外全为零，包括零频；零向量也属于此情形。$N=1$ 时 $W$ 恒为零，只有 $v=z$ 才取等。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 记 $M_s=\sum_k|k|^s|\widehat f_k|$。只在 $|\ell|>m$ 的尾部估计，所以 $\ell\ne0$。对第一项，从 $|\widehat f_\ell|/\ell^2$ 中提出 $(m+1)^{-s-2}$，得 $\|u-u_m^{\mathrm G}\|_\infty\le (m+1)^{-s-2}M_s$；对混叠项只能统一使用 $1/k_N(\ell)^2\le1$，得上界 $(m+1)^{-s}M_s$。因此两个可保证的代数阶分别是 $O((m+1)^{-s-2})$ 和 $O((m+1)^{-s})$。例如每个网格的 $\ell=N+1$ 都折回 $k_N(\ell)=1$，没有一致的 $1/k_N(\ell)^2\lesssim1/\ell^2$ 可用于把同一步估计提升两阶。这只说明该论证的范围，不断言每个固定右端都会达到混叠界。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 模 $6$ 折返后，频率 $7,5$ 均落在 $1$，两项抵消；$4$ 落在 $2$，$6$ 落在 $0$。故 $J_3 f=2T_2-\tfrac12 T_0=4x^2-\tfrac52$。$x=1/2$ 对应 $\theta=\pi/3$，代入原函数的四个余弦项得到 $\tfrac12-\tfrac12+2(-\tfrac12)-\tfrac12=-\tfrac32$，与插值值相同。$x=0$ 对应 $\theta=\pi/2$，前两个奇次项均为零，$T_4(0)=1$、$T_6(0)=-1$，所以原函数值为 $5/2$，插值值为 $-5/2$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 对 $0\le\theta\le\pi$，$\cos(k(\pi-\theta))=(-1)^k\cos(k\theta)$，所以 $T_k(-x)=(-1)^kT_k(x)$。求导得到 $-T_k'(-x)=(-1)^kT_k'(x)$。用正文中 $T_k'(1)=k^2$ 得 $T_k'(-1)=(-1)^{k-1}k^2$。因为 $\rho_n(2n+1)=1$，端点 $1$ 的真实导数减插值导数为 $(2n+1)^2-1=4n(n+1)$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 由 $|T_k(x)|\le1$，尾和的最大绝对值不超过 $\sum_{k>n}2q^k$。在 $x=1$ 每项都取其正上界，所以
$$
\|f_q-P_n f_q\|_\infty=\frac{2q^{n+1}}{1-q}.
$$
命题 3.2 给出的插值上界正好是这个数的两倍，但右侧仅为上界。例中 $x=1$ 处插值误差为零而截断误差达到最大；在任何区间内部，混叠是带符号地与尾和相减，不能把逐项绝对值上界当成实测误差。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 令 $p=J_n f$，并用 $\varepsilon=1$ 记偶函数、$\varepsilon=-1$ 记奇函数。因 $-x_j=x_{n-j}$，多项式 $x\mapsto\varepsilon p(-x)$ 在每个节点的值都是 $\varepsilon f(-x_j)=f(x_j)$。它的次数不超过 $n$，由唯一性等于 $p$，故保留奇偶性。偶多项式的所有奇次系数为零，若 $n$ 为奇数，最高可能次数因而是 $n-1$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 因 $\sum_{k\ge1}k^{-2}<\infty$，定义 $f$ 的级数一致收敛。命题 3.2 给 $\|f-J_n f\|_\infty\le2\sum_{k>n}k^{-2}\le2/n$。又因 $T_k(1)=1$、$T_k(x)\le1$，对每个正整数 $M$ 和 $x<1$，
$$
\frac{f(1)-f(x)}{1-x}\ge
\sum_{k=1}^M\frac{1-T_k(x)}{k^2(1-x)}.
$$
右侧在 $x\uparrow1$ 时趋于 $M$，因而左侧差商的下极限至少是任意 $M$。所以左差商趋于正无穷，没有有限左导数。最后，由混叠公式和 $T_s'(1)=s^2$（$s=0$ 时也成立），
$$
(J_n f)'(1)=\sum_{k\ge1}k^{-2}\rho_n(k)^2
\ge\sum_{k=1}^n k^{-2}k^2=n.
$$
这个等式中的级数对固定 $n$ 绝对收敛，因为 $\rho_n(k)^2\le n^2$。函数值的一致收敛并没有解决端点微分问题。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 端点仿射函数为 $\ell(x)=1/2+3x/2$。当 $N=2$ 时唯一内点是 $0$，故 $-p_2''=2$，即 $p_2=\ell+1-x^2$。真实解为
$$
u(x)=\ell(x)+1-x^2+\frac{x(1-x^2)}6 :
$$
末项在两端为零，且其负二阶导数为 $x$。因此误差绝对值最大为 $1/(9\sqrt3)$，在 $x=\pm1/\sqrt3$ 取得（$x-x^3$ 的导数为 $1-3x^2$，端点误差为零）。当 $N=3$ 时，$f\in\mathcal P_{N-2}$，命题 4.1 保证重现；也可直接看到两个内点样值定出的那条直线就是 $f$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 因 $\sin\theta_j\ne0$ 且 $\sin(N\theta_j)=0$，$U_{N-1}(x_j)=0$。此外，
$$
\sin((N+1)\theta_j)=(-1)^j\sin\theta_j,\qquad
\sin((N-1)\theta_j)=-(-1)^j\sin\theta_j .
$$
所以 $U_N(x_j)=-U_{N-2}(x_j)$，而 $-U_{N-2}$ 已符合插值次数限制。若零端点且 $f=U_{N-1}$，配点替换的源项恒为零，得到 $p_N=0$；真实解若也为零，就从 $-u''=0$ 推得 $U_{N-1}\equiv0$，与其非零首项矛盾。这是某个随 $N$ 变化的模式被漏掉，并不与针对固定连续源项的逼近误差界矛盾。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 写 $I_N^{\mathrm{int}}g=\sum_{k=0}^{N-2}b_k U_k$。在第 $j$ 个内点乘 $\sin\theta_j$，有 $g_j\sin\theta_j=\sum_k b_k\sin((k+1)\theta_j)$。再乘 $\sin((m+1)\theta_j)$ 并对 $j$ 求和，由定理 4.3 证明中的离散正交性得
$$
b_m=\frac2N\sum_{j=1}^{N-1}g_j\sin\theta_j\sin((m+1)\theta_j),
\qquad 0\le m\le N-2 .
$$
若样值为指定的第 $r$ 正弦模式除以 $\sin\theta_j$，和中留下两个正弦的内积，结果恰为 $b_{r-1}=1$、其余系数零。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 由命题 4.1，配点误差为内点数据误差的零端点响应，加上 $\Delta\ell(x)=\eta_-(1-x)/2+\eta_+(1+x)/2$。前者与它的一阶导数分别由定理 4.4 给出上界 $\pi\delta/(2\sqrt2)$ 与 $\pi\delta/\sqrt2$。后者的最大绝对值等于 $\max\{|\eta_-|,|\eta_+|\}$（它在两个值之间线性变化），导数是 $(\eta_+-\eta_-)/2$。相加得到
$$
\|\Delta p_N\|_\infty\le\frac{\pi\delta}{2\sqrt2}+\max\{|\eta_-|,|\eta_+|\},
\qquad
\|(\Delta p_N)'\|_\infty\le\frac{\pi\delta}{\sqrt2}+\frac{|\eta_+-\eta_-|}{2}.
$$
若两个端点误差相同，仿射误差只是整体平移，因此不贡献一阶导数误差。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 给定的 $r$ 满足 $0<r<1$，且 $a=(r+r^{-1})/2$、$\sqrt{a^2-1}=(r^{-1}-r)/2$。令 $x=\cos\theta$。两条收敛的几何级数给
$$
1+2\sum_{k\ge1}r^k\cos(k\theta)
=\frac{1-r^2}{1-2r\cos\theta+r^2}.
$$
又因 $a-x=(1-2rx+r^2)/(2r)$，所以
$$
f(x)=\frac1{\sqrt{a^2-1}}\left(1+2\sum_{k\ge1}r^kT_k(x)\right).
$$
次数 $N-2$ 的截断使一致误差不超过 $2r^{N-1}/[\sqrt{a^2-1}(1-r)]$，因为 $|T_k|\le1$。代入 (4.6) 得
$$
\|u'-p_N'\|_\infty\le
\frac{2\sqrt2\,\pi}{\sqrt{a^2-1}(1-r)}\,r^{N-1}.
$$
可见几何因子是 $r=a-\sqrt{a^2-1}$；若极点 $a$ 向右端点 $1$ 靠近，$r$ 向 $1$ 靠近，不能在这样的源项族上得到同一个严格小于 $1$ 的因子。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 从 $P_1=x$、$P_2=(3x^2-1)/2$、$P_3=(5x^3-3x)/2$ 积分得到
$$
\phi_1=\frac{x^2-1}{2},\qquad
\phi_2=\frac{x^3-x}{2},\qquad
\phi_3=\frac{5x^4-6x^2+1}{8}.
$$
这三个表达式在 $x=\pm1$ 都为零，一阶导数分别为对应的 $P_k$。由 (5.7) 刚度矩阵是 $\operatorname{diag}(2/3,2/5,2/7)$；改用 $\psi_k=\sqrt{(2k+1)/2}\phi_k$，每行、每列同尺度重标后矩阵为 $3\times3$ 单位矩阵。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 由 $-u''=P_m$，有 $u'=-\phi_m+C$。对 $m\ge2$，式 (5.6) 中 $P_{m+1},P_{m-1}$ 都与常数正交，所以 $\int\phi_m=0$；而真解两端相等给 $\int u'=0$，即 $C=0$。于是
$$
u'=\frac{P_{m-1}-P_{m+1}}{2m+1}.
$$
系数只在 $k=m-1,m+1$ 非零，分别为 $1/(2m+1),-1/(2m+1)$。由常系数时的积分截断性质，$u_N'$ 保留次数小于 $N$ 的项，故能量误差平方为
$$
\frac1{(2m+1)^2}
\left(\frac{2\mathbf 1_{\{m-1\ge N\}}}{2m-1}
+\frac{2\mathbf 1_{\{m+1\ge N\}}}{2m+3}\right).
$$
当 $N\ge m+2$ 时两项都消失，这也正符合真实解的最高次数。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 导数项在对角线上等于 $2/(2k+1)$，非对角为零。反作用项为 $\lambda\int\phi_k\phi_m$。当 $m=k$，正交性消去 $P_{k+1}P_{k-1}$ 的交叉项；当 $m=k+2$，两个表达式里只有 $P_{k+1}$ 重合，且符号相反。所以
$$
\begin{aligned}
S_{kk}
&=\frac2{2k+1}
+\frac{\lambda}{(2k+1)^2}
 \left(\frac2{2k-1}+\frac2{2k+3}\right),\\
S_{k,k+2}
&=-\frac{2\lambda}{(2k+1)(2k+3)(2k+5)} ,
\end{aligned}
$$
第二行只在 $k+2\le N-1$ 时出现。更一般地，两组次数 $\{k-1,k+1\}$ 与 $\{m-1,m+1\}$ 若不相交，反作用项即为零；不同奇偶的下标必对应不同奇偶的次数组，故按奇、偶重排后得到两个独立的块。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 积分方程得 $a(x)u'(x)=-x+C$。因 $a$ 为偶函数，$\int_{-1}^1 x/a(x)\,dx=0$；零端点又给 $\int u'=0$，故 $C=0$。由右端点起积分，
$$
u(x)=\frac{\log(1+\alpha)-\log(1+\alpha x^2)}{2\alpha}.
$$
该函数也在 $-1$ 取零。$V_2$ 由 $\phi_1=(x^2-1)/2$ 张成。设 $u_2=y_1\phi_1$，将 $\phi_1$ 作测试函数得
$$
y_1\left(\frac23+\frac{2\alpha}{5}\right)
=\int_{-1}^1\phi_1(x)\,dx=-\frac23,\qquad
u_2(x)=\frac{1-x^2}{2(1+3\alpha/5)} .
$$
一个导数是 $-x/(1+\alpha x^2)$，另一个是 $-x/(1+3\alpha/5)$；若它们在整个区间一致，就会要求 $x^2=3/5$ 对所有非零 $x$ 成立。故 $\alpha>0$ 时两解不同。$\alpha\downarrow0$ 时两者则都趋于常材料解 $(1-x^2)/2$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 因权重与节点上的 $a$ 值为正，求积能量为零恰当且仅当 $v_N'$ 在每个节点都为零。若 $M<N-1$，从维数 $N-1$ 的 $V_N$ 到 $\mathbb R^M$ 的导数取值映射必有非零核。若 $M\ge N$，次数至多 $N-1$ 的 $v_N'$ 有至少 $N$ 个不同零点便只能恒为零；再用端点值得 $v_N=0$，所以矩阵正定。
当 $M=N-1$ 时，任何非零而在所有节点为零的候选导数应为 $q(x)=\prod_{j=1}^{N-1}(x-t_j)$ 的非零倍数。这个导数来自 $V_N$ 当且仅当 $\int_{-1}^1q(x)\,dx=0$，因为从 $-1$ 积分后还须在 $1$ 取零。因此矩阵正定当且仅当该积分**非零**。例如 $N=2$ 时，单节点 $t_1=1/2$ 给积分 $-1$，矩阵正定；单节点 $t_1=0$ 则积分为零，非零的 $\phi_1$ 被误判为零能量，矩阵奇异。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**解 6.1。** 恒等式 $fg=\sin(6x)/2$ 表明连续投影为零。$M=9$ 时在所有节点上 $e^{i6x_m}=e^{-i3x_m}$，故样值等于 $-\sin(3x_m)/2$。这是保留带内的三角多项式，取回的正是 $-\sin(3x)/2$，不是零。$M=10$ 时样值等于 $-\sin(4x_m)/2$，其 $\pm4$ 与 $-3,\ldots,3$ 不同余，投影为零。第二种网格读对了低频，仍没有恢复真正的 $\pm6$ 项。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**解 6.2。** 由定理 6.2，只取 $|k|\le3$ 的最小点数是 $3\cdot3+1=10$。取 $f=g=e_3$，积为 $e_6$，在 $9$ 点网格上会被读为第 $-3$ 项，尽管其真实系数是零。若要取全 $|k|\le6$，这 $13$ 个频率在 $13$ 点网格上两两不同余，故够用。继续用 $e_6$ 做反例：当 $1\le M\le12$ 时，$6-M\in[-6,5]$，不存在的这一项会被读成 $1$。特别是 $M=12$ 时在 $-6$ 处出错。所以同时读回整带至少需要 $13$ 点。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**解 6.3。** 连续卷积的频率绝对值至多 $K_1+K_2$。对 $|k|\le K_0$ 和 $\ell\ne0$，有 $|k+\ell M|\ge M-K_0>K_1+K_2$，所以式 (6.3) 的非零折返项全无，只读到真实系数。若 $M=K_0+K_1+K_2$ 且 $M\ge2K_0+1$，取 $f=e_{K_1},g=e_{K_2}$。乘积的正频率 $K_1+K_2$ 恰好折到 $-K_0$，取到系数 $1$，但该项的真实系数为零。假定 $M\ge2K_0+1$ 也保证要取的频率本身没有互相重合。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**解 6.4。** 要求 $3K<M$，故 $M=24$ 时 $K\le7$，$M=25$ 时 $K\le8$；两个最大值都满足输入的 $M\ge2K+1$。当 $M=24,K=8$ 时，真实的 $e_8^2=e_{16}$ 在网格上与 $e_{-8}$ 完全相同，因为 $16-(-8)=24$。式 (6.2) 会在 $-8$ 读到 $1$，而真实的这一项为零。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**解 6.5。** 系数的指数上界保证 Fourier 级数绝对一致收敛，且其和为原函数：差函数的每个系数都为零，由三角多项式在 $L^2$ 中稠密，两者在 $L^2$ 中相等，再用连续性得逐点相等。于是可在 (6.2) 的有限采样和中逐项代入 Fourier 展开，仍得 (6.3)。对 $\ell\ne0$，$|k+\ell M|\ge|\ell|M-K$，所以
$$
|\widetilde h_k-\widehat h_k|
\le\sum_{\ell\ne0} C e^{-\alpha(|\ell|M-K)}
 =2Ce^{\alpha K}\sum_{n=1}^{\infty}e^{-\alpha nM}
 =\frac{2Ce^{-\alpha(M-K)}}{1-e^{-\alpha M}} .
$$
此处求的是同一个 $h$ 的取样误差，不是先把 $h$ 截断后又乘了别的函数的误差。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** 在 $0,2\pi/3,4\pi/3$ 上，$Da$ 为 $1,-1/2,-1/2$，$a^2$ 为 $0,3/4,3/4$，所以 $\langle Da,a^2\rangle_3=-1/4$。代入 (7.6)，保守写法的能量变化率为 $-1/8$，平流写法为 $1/4$。因为 $D(-a)=-Da$ 且 $(-a)^2=a^2$，共有因子变号，两变化率分别变为 $1/8,-1/4$。可见未拆分的空间方程不只是有时增加能量，在另一些初值上也会减少能量。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** 由 (7.6)，
$$
\langle a,F_\theta(a)\rangle_M
=\bigl(\theta/2-(1-\theta)\bigr)\langle Da,a^2\rangle_M .
$$
取 $\theta=2/3$ 使括号恒为零，适用于任意网格上的对应反对称 $D$ 和所有初值。若希望在 $M=3$ 也对所有初值守恒，练习 7.1 的非零因子强制 $\theta/2-(1-\theta)=0$，所以固定 $M=3$ 时已经唯一。均值对任一 $\theta$ 都守恒，并不能决定这个比例。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** 在连续圆上，$a$ 对应的三角多项式平方为 $(1-\cos4x)/2$，导数只含 $\pm4$，所以 (7.2) 取样为零。$5$ 点网格上 $\cos4x_m=\cos x_m$ 且 $\sin4x_m=-\sin x_m$，故 $D(a^2)_m=\sin x_m/2$，而 $(aDa)_m=\sin4x_m=-\sin x_m$。代回得
$$
[F_{\mathrm{c}}(a)]_m=-\tfrac14\sin x_m,\quad
[F_{\mathrm{a}}(a)]_m=\sin x_m,\quad
[F_{\mathrm{s}}(a)]_m=\tfrac16\sin x_m.
$$
最后一个向量不为零，但 $\sin x_m$ 与 $\sin2x_m$ 在 $5$ 点采样内积下正交：乘积等于 $(\cos x_m-\cos3x_m)/2$，两项平均均为零。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 因为 $K\ge2$，$-P_K\partial_x(\sin^2x/2)=-\sin(2x)/2$ 不被截去。它的范数平方是 $1/8$，故一步 Euler 的增量是 $\tau^2/16$，初始能量 $1/4$ 变成 $1/4+\tau^2/16$。对隐式中点，在小步的局部唯一解 $b$ 上，令 $z=(u+b)/2$，有 $E(b)-E(u)=\langle z,b-u\rangle=\tau\langle z,F(z)\rangle=0$。这用到的是中点处仍有能量正交恒等式，而不要求沿时间的近似轨迹等于精确解。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 由 $P_K U_0\to U_0$ 在 $L^2$ 中成立，每个近似的能量恒定给出 $E(u_K(t))=E(P_KU_0)\to E(U_0)$。若 $u_K(t)\to U_*(t)$ 强 $L^2$，由反三角不等式范数收敛，便有 $E(U_*(t))=E(U_0)$，与严格下降矛盾。另一方面，$v_K(x)=\sqrt2\sin(Kx)$（$K\ge1$）是一列规范正交实函数，均值皆为零且 $E(v_K)=1/2$。对任意固定 $g\in L^2$，Bessel 不等式使 $\sum_K|\langle v_K,g\rangle|^2<\infty$，于是单项趋零。故弱极限为零、能量也为零，平方能量在弱极限中确实可能丢失。

</div>
