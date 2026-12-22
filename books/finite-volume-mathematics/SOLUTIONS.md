# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 因为 $a<0$，界面取右侧单元的值。由式 (1.3)，
$$
(F_{1/2}^0,F_{3/2}^0,F_{5/2}^0,F_{7/2}^0)
=-2(0,1,2,3)=(0,-2,-4,-6).
$$
周期性给出 $F_{-1/2}^0=F_{7/2}^0=-6$。代入式 (1.2)：
$$
\begin{aligned}
U_0^1&=3-\tfrac14(0-(-6))=\tfrac32,\\
U_1^1&=0-\tfrac14(-2-0)=\tfrac12,\\
U_2^1&=1-\tfrac14(-4-(-2))=\tfrac32,\\
U_3^1&=2-\tfrac14(-6-(-4))=\tfrac52.
\end{aligned}
$$
第 $3$ 格的上游是它右侧的第 $0$ 格。这里 $h=1$，更新前的质量为 $3+0+1+2=6$，更新后为 $\tfrac32+\tfrac12+\tfrac32+\tfrac52=6$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 将式 (1.2) 乘以 $h$，对 $j=p,\ldots,p+m-1$ 求和。每个内部界面的通量在左格出现一次负号，在右格出现一次正号，因此
$$
h\sum_{k=0}^{m-1}\bigl(U_{p+k}^{n+1}-U_{p+k}^{n}\bigr)
=\Delta t\bigl(F_{p-1/2}^n-F_{p+m-1/2}^n\bigr).
$$
即使这段网格跨过周期接缝，相邻两格仍使用同一个通量，下标回绕并不改变抵消。

若单个界面不共享，则其左格有一项 $-\Delta t P$，右格有一项 $+\Delta t Q$。按命题 1.4 的求和方法，其余界面全部抵消。因此整圈的一步质量变化为 $\Delta t(Q-P)$。由于 $\Delta t>0$，这一步守恒当且仅当 $P=Q$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 等号成立的充要条件是
$$
D_jD_{j-s}\ge0\qquad\text{对所有 }j.
$$
命题 1.5 的证明中，每格的三角不等式都有非负的差额，而移位求和不改变总和。因为 $h>0$，总差额为零当且仅当每格的差额都为零。两个权重 $1-\nu$ 与 $\nu$ 均严格为正，故第 $j$ 格取等号当且仅当 $D_j$ 与 $D_{j-s}$ 同号，或至少一个为零。这正是所写的条件。

取 $U=(1,0,0,0)$。先令 $V=(0,0,1,0)$，两者的质量均为 $h$。按式 (1.4)，更新后的差为 $(\tfrac12,\tfrac12,-\tfrac12,-\tfrac12)$，所以距离仍是 $2h$。再令 $V=(0,1,0,0)$，质量仍与 $U$ 相同。这时更新后的差为 $(\tfrac12,0,-\tfrac12,0)$，距离从 $2h$ 降到 $h$。后一对数据的相邻正差与负差在第 $1$ 格恰好抵消。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 初值为 $U^0=(1,0,0,0)$。由式 (1.4)，第一步得到 $(1-\nu,\nu,0,0)$。第二步中，第 $0$ 格保留本格的 $(1-\nu)^2$，第 $1$ 格从本格与上游格各得 $\nu(1-\nu)$，第 $2$ 格从上游格得到 $\nu^2$，第 $3$ 格仍为零。因此
$$
U^2=\bigl((1-\nu)^2,\,2\nu(1-\nu),\,\nu^2,\,0\bigr).
$$

精确输运把染色段移到 $[2\nu h,(1+2\nu)h)$，尚未绕过接缝。若 $0<\nu\le\tfrac12$，它在第 $0$ 格内的长度为 $(1-2\nu)h$，在第 $1$ 格内的长度为 $2\nu h$。若 $\tfrac12<\nu<1$，它在第 $1$ 格内的长度为 $(2-2\nu)h$，在第 $2$ 格内的长度为 $(2\nu-1)h$。除以 $h$ 得
$$
\bar u(t_2)=
\begin{cases}
(1-2\nu,\,2\nu,\,0,\,0),&0<\nu\le\tfrac12,\\
(0,\,2-2\nu,\,2\nu-1,\,0),&\tfrac12<\nu<1.
\end{cases}
$$
两种情形下，$U^2-\bar u(t_2)$ 分别为 $\nu^2(1,-2,1,0)$ 和 $(1-\nu)^2(1,-2,1,0)$，故
$$
\|U^2-\bar u(t_2)\|_{1,h}=4h\min\{\nu,1-\nu\}^2.
$$

第一步开始时，初始密度在每一格内确实是常数，所以平移分段常数再平均给出了精确平均。一步后，精确染色段是 $[\nu h,(1+\nu)h)$，它只占第 $0$、$1$ 格的一部分。第二步迎风更新平移的是重新铺满这两格的平均值，而不是那段染色区间。两种剖面的格内总量相同，下一步跨过界面的量却不同。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 由命题 2.2，单跳的守恒速度是
$$
s=\frac{1/2-9/2}{-1-(-3)}=-2.
$$
弦在 $k=-2$ 处的值为 $L(-2)=(9/2+1/2)/2=5/2$，而 $f(-2)=2$。这是上跳，故熵系数为 $2(L(-2)-f(-2))=1>0$，单跳不是熵解。

由命题 2.4 及 $f'(v)=v$，真正的剖面为
$$
U(\xi)=
\begin{cases}
-3,&\xi\le -3,\\
\xi,&-3<\xi<-1,\\
-1,&\xi\ge -1.
\end{cases}
$$
在 $\xi=0$ 两侧的迹都是 $-1$，因此 $G_f(-3,-1)=1/2$。不合熵条件的单跳在 $t>0$ 时位于 $x=-2t<0$，所以它也把右态 $-1$ 留在固定界面，碰巧给出同一个流量。只核对这一个面上的流量，不能判定整个剖面是否合熵。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 在 $v\le 0$ 时 $f(v)=0$，在 $v>0$ 时 $f(v)=v^3$。两段的一、二阶导数都连续接到零，且 $f''(v)=6\max\{v,0\}\ge 0$，故 $f$ 是 $C^2$ 凸函数。

按命题 2.4，在 $[-2,1]$ 上最小化 $f(v)-\xi v$。若 $\xi<0$，其导数 $f'(v)-\xi$ 为正，故取 $-2$；若 $\xi=0$，最小点是整个 $[-2,0]$，按约定取最左端。若 $0<\xi<3$，导数在 $v=\sqrt{\xi/3}$ 处从负变正。若 $\xi\ge 3$，目标函数在区间上非增，且在 $v<1$ 时导数为负，故取 $1$。因此
$$
U(\xi)=
\begin{cases}
-2,&\xi\le 0,\\
\sqrt{\xi/3},&0<\xi<3,\\
1,&\xi\ge 3.
\end{cases}
$$
零速处的两迹是 $-2$ 和 $0$，对应的通量同为零。这个上跳连接的是 $-2$ 与 $0$，而不是原来的 $-2$ 与 $1$。$f$ 在 $[-2,0]$ 上为常数，正是命题 2.2 允许上跳的仿射情形。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 命题 2.4 证明中的最小点比较适用于任意选取的最小点。用速度 $\xi<0$ 与速度 $0$ 比较，得到 $U(\xi)\le w$ 对每个 $w\in M_0$ 成立；用 $0$ 与 $\xi>0$ 比较，得到 $w\le U(\xi)$。取单侧极限便有
$$
U(0^-)\le\min M_0,\qquad U(0^+)\ge\max M_0.
$$
另一方面，在命题 2.6 证明中的最小化不等式里令 $\xi\to 0^\pm$，可知两个迹都属于 $M_0$。所以两个不等式都取等号。

由命题 2.6，$G_f(l,r)=f(l)$ 当且仅当 $l\in M_0$。若 $f'(l)\ge 0$，凸性使 $f'$ 在 $[l,r]$ 上非负，故 $l$ 是最小点。反之，若 $l$ 是最小点，则对足够小的 $h>0$，$(f(l+h)-f(l))/h\ge 0$，取极限得 $f'(l)\ge 0$。同理，若 $f'(r)\le 0$，则 $f$ 在区间上非增，故 $r\in M_0$；若 $r\in M_0$，则 $(f(r)-f(r-h))/h\le 0$，取极限得 $f'(r)\le 0$。因此右端取到通量的充要条件是 $f'(r)\le 0$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 按从一格到下一格的方向记面通量。由命题 2.7，
$$
G_f(2,-2)=2,\qquad G_f(-2,1)=0,\qquad G_f(1,2)=\frac12.
$$
第一格与第二格之间是下跳，且两端流量相等。由命题 2.2，它是静止激波。第三个通量是第三格右面、也是第一格左面所用的通量。

按第 2.4 节的更新式，新格值依次为
$$
2-\frac15(2-1/2)=\frac{17}{10},\qquad
-2-\frac15(0-2)=-\frac85,\qquad
1-\frac15(1/2-0)=\frac9{10}.
$$
新格值之和为 $17/10-8/5+9/10=1$，等于原来的 $2-2+1$。三格等宽，因此前后总量都等于 $\Delta x$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 写
$$
P(v)=\tfrac12\bigl(\max\{v,0\}\bigr)^2,\qquad
N(v)=\tfrac12\bigl(\max\{-v,0\}\bigr)^2 .
$$
由命题 2.7，$G_f(a,b)=\max\{P(a),N(b)\}$。因为 $P$ 非降、$N$ 非增，增大 $a$ 不会减小流入通量，增大 $c$ 不会增大流出通量，所以 $H$ 对 $a,c$ 非降。

对于中间格，要同时计算两个面的变化。若 $x\le y$，则 $\max\{y,K\}-\max\{x,K\}$ 在 $0$ 与 $y-x$ 之间：$y$ 和 $K$ 都不超过 $\max\{x,K\}+y-x$。用这一事实，对 $-M\le b_1\le b_2\le M$ 有
$$
\begin{aligned}
&\bigl(G_f(b_2,c)-G_f(b_1,c)\bigr)
 +\bigl(G_f(a,b_1)-G_f(a,b_2)\bigr)\\
&\qquad\le P(b_2)-P(b_1)+N(b_1)-N(b_2)\\
&\qquad=\int_{b_1}^{b_2}|v|\,dv\le M(b_2-b_1).
\end{aligned}
$$
积分等式用了 $P'(v)-N'(v)=|v|$，在 $v=0$ 处两导数均为零。因此
$$
H(a,b_2,c)-H(a,b_1,c)\ge (1-\lambda M)(b_2-b_1)\ge 0 .
$$
这证明了第三个方向的单调性。令 $d=\min\{a,b,c\}$、$e=\max\{a,b,c\}$。逐个比较坐标，并用相同的流入流出相消，得
$$
d=H(d,d,d)\le H(a,b,c)\le H(e,e,e)=e .
$$

若 $\lambda M>1$，取 $0<\varepsilon<\min\{M,\,2(M-1/\lambda)\}$，令 $a=M$、$b=c=M-\varepsilon$。这些值都在规定区间内，且两个面通量分别为 $M^2/2$ 和 $(M-\varepsilon)^2/2$。于是
$$
H(a,b,c)
=M+\varepsilon\bigl(\lambda(M-\varepsilon/2)-1\bigr)>M,
$$
所需反例成立。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 由式 (3.1)，$T(W)_j=W_j-\nu(W_j-W_{j-1})$。两格时第 $0$ 格的左邻为第 $1$ 格，第 $1$ 格的左邻为第 $0$ 格，所以
$$
T(W)=\bigl((1-\nu)W_0+\nu W_1,\ (1-\nu)W_1+\nu W_0\bigr).
$$
两个系数都非负，故当输入逐项增大时，两个输出都不会减小。系数之和为 $1$，所以输出也仍在 $I$ 中。

总量相同意味着 $\Delta x(U_0-V_0+U_1-V_1)=0$。由于 $\Delta x>0$，若记 $h=U_0-V_0$，则 $U_1-V_1=-h$。代入更新式，
$$
T(U)-T(V)=\bigl((1-2\nu)h,-(1-2\nu)h\bigr),
$$
故
$$
\|T(U)-T(V)\|_{1,\Delta x}
=2\Delta x\,|1-2\nu|\,|h|
=|1-2\nu|\|U-V\|_{1,\Delta x}.
$$
$\nu=0$ 时数据不变；$\nu=\tfrac12$ 时两格都变成原来两格的算术平均，故同总量的两组数据变得相同；$\nu=1$ 时两格交换位置，绝对误差总量不变。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 对任意实数 $x$，分别看 $x\ge 0$ 与 $x<0$，可得 $2x_+=|x|+x$。对更新后的差逐项使用这个恒等式：
$$
2\Delta x\sum_j\bigl(T(U)_j-T(V)_j\bigr)_+
=\|T(U)-T(V)\|_{1,\Delta x}+\mathcal M(T(U))-\mathcal M(T(V)).
$$
右端的第一项由定理 3.4 不超过 $\|U-V\|_{1,\Delta x}$，而后两项之差由守恒等于 $\mathcal M(U)-\mathcal M(V)$。对更新前的差用同一个恒等式，便得到所求不等式。

若 $U\le V$，保序性给出 $T(U)\le T(V)$。所以更新后的绝对误差总量恰是 $\mathcal M(T(V))-\mathcal M(T(U))$。由守恒，这等于 $\mathcal M(V)-\mathcal M(U)$；又因 $U\le V$，后者就是 $\|U-V\|_{1,\Delta x}$。若 $V\le U$，交换两组数据即可。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 若 $U\le V$，则用来计算 $S(U)_j$ 的两个数分别不超过用来计算 $S(V)_j$ 的两个数，取最大值后仍保持这个次序。常值输入时两个数相同，输出就是原来的常值。一般地，这两个数都在 $[\min_i U_i,\max_i U_i]$ 中，取最大值也还在这个区间内。

取 $U=(1,0,0)$、$V=(0,0,0)$。按周期下标计算，$S(U)=(1,1,0)$，$S(V)=(0,0,0)$，因此离散 $L^1$ 误差由 $1$ 增到 $2$。同时 $\mathcal M(U)=1$，而 $\mathcal M(S(U))=2$，所以 $S$ 不保守。命题 3.2 表明，式 (3.1) 在这个周期网格上无论取何种通量都保守，故 $S$ 不能写成这种更新。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 把 $G_d$ 代入式 (3.1)，两个界面上的 $f(c)$ 抵消，整理得
$$
H(\ell,c,r)=(1-\lambda d)c
+\frac{\lambda}{2}\bigl[d\ell+f(\ell)+dr-f(r)\bigr].
$$
在 $I=[-1,2]$ 上，函数 $v\mapsto dv+f(v)$ 与 $v\mapsto dv-f(v)$ 的导数分别是 $d+v$ 与 $d-v$。因 $d\ge 2$，两者均非负，由中值定理，这两个函数都非减。又因 $\lambda\ge 0$，$H$ 对 $\ell,r$ 分别非减。对 $c$，斜率为 $1-\lambda d$。由于 $I$ 中有两个不同的值，若斜率为负，增大 $c$ 就一定使 $H$ 减小。因此所求步长恰为 $0\le\lambda\le 1/d$。

对这些步长，命题 3.2 给出保守、保序和离散最大原理：每个 $T(U)_j$ 都在 $[\min_i U_i,\max_i U_i]$ 内，故 $T$ 把 $I^N$ 映到自身。定理 3.4 随即给出 $\|T(U)-T(V)\|_{1,\Delta x}\le \|U-V\|_{1,\Delta x}$，对所有 $U,V\in I^N$ 成立。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 设 $U\le V$，令 $D=S(V)-S(U)$。由于 $V_j-U_j\ge 0$，有 $\|V-U\|_{1,\Delta x}=\mathcal M(V)-\mathcal M(U)$。用收缩假设和总量保持，得到
$$
\Delta x\sum_j|D_j|
\le\|V-U\|_{1,\Delta x}
=\mathcal M(V)-\mathcal M(U)
=\Delta x\sum_j D_j.
$$
即 $\Delta x\sum_j(|D_j|-D_j)\le 0$。但每项 $|D_j|-D_j$ 都非负，且 $\Delta x>0$，所以每项都必须为零。这意味着每个 $D_j\ge 0$，也就是 $S(U)\le S(V)$。结合定理 3.4，在保持总量的更新中，保序性与离散 $L^1$ 收缩互相推出。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 循环平移只重排求和项，不改变离散 $L^1$ 范数。由
$$
U-S^kU=\sum_{\ell=0}^{k-1}S^\ell(U-SU)
$$
和三角不等式，得 $\|U-S^kU\|_{1,h}\le k\|U-SU\|_{1,h}$。除以 $h$，再用定义 4.1 后的距离恒等式，即得第一条。

命题 4.2 的证明给出 $HS=SH$，连续交换 $k$ 次就有 $HS^k=S^kH$。$U$ 和 $S^kU$ 都在 $J^N$，所以可用定理 3.4：
$$
hQ_k(HU)=\|HU-H(S^kU)\|_{1,h}
\le \|U-S^kU\|_{1,h}=hQ_k(U).
$$
取 $U=(2,-1,0,2,-1,0)$，则 $S^3U=U$，故 $Q_3(U)=0$，但 $U$ 不是常值。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 记 $a_j=\inf_{I_j}v_0$、$b_j=\sup_{I_j}v_0$。若 $a_j=b_j$，该格没有平均误差。否则令
$$
r(x)=\frac{v_0(x)-a_j}{b_j-a_j},\qquad
\mu=\frac{U_j^0-a_j}{b_j-a_j}=\frac1h\int_{I_j}r(x)\,dx.
$$
因 $0\le r,\mu\le 1$，将 $r-\mu$ 写成 $(1-r)(-\mu)+r(1-\mu)$，有
$$
|r-\mu|\le (1-r)\mu+r(1-\mu).
$$
积分后得到 $\int_{I_j}|v_0-U_j^0|\le 2h(b_j-a_j)\mu(1-\mu)\le h(b_j-a_j)/2$。

各格振幅之和不超过 $\operatorname{Var}_{\mathrm{per}}(v_0)$。具体地，给定 $\varepsilon>0$，在每格选两点，使其值差的绝对值距该格振幅不超过 $\varepsilon/N$。把这些点连同 $0,L$ 排成一个分割，去掉重复点。每格选出的两点在分割中相邻，因此分割和至少为 $\sum_j(b_j-a_j)-\varepsilon$。用定义 4.3 并令 $\varepsilon$ 趋于零，就得到振幅之和的上界。将各格误差相加，即得所求估计。

取 $L=2$、$N=2$，在 $[1/2,3/2)$ 上令 $v_0=1$，在周期内其余部分令 $v_0=0$。两个格平均都是 $1/2$，所以误差的 $L^1$ 范数是 $1$。周期内有两道大小为 $1$ 的跳跃，分割和至多为 $2$，而分点 $0,1/2,3/2,2$ 取到 $2$。因此右端也是 $1$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 例 4.5 给出 $\sum_j p_j^n=1$ 和递推 $p_j^{n+1}=(1-\nu)p_j^n+\nu p_{j-1}^n$。每层只有有限项非零，可以直接换下标，得到
$$
\mu_{n+1}=(1-\nu)\mu_n+\nu\sum_j(j+1)p_j^n=\mu_n+\nu.
$$
初始权重都在 $j=0$，所以 $\mu_n=n\nu$。再记 $M_n=\sum_j j^2p_j^n$。同样换下标，并展开 $(j+1)^2$，得 $M_{n+1}=M_n+2\nu\mu_n+\nu$。由于 $\sigma_n^2=M_n-\mu_n^2$，
$$
\sigma_{n+1}^2-\sigma_n^2
=2\nu\mu_n+\nu-\bigl[(\mu_n+\nu)^2-\mu_n^2\bigr]
=\nu(1-\nu).
$$
初始方差为零，故 $\sigma_n^2=n\nu(1-\nu)$。由 $t_n=n\tau$ 和 $\nu=c\tau/h$，中心与标准差分别为
$$
h\mu_n=ct_n,\qquad h\sigma_n=\sqrt{ct_n h(1-\nu)}.
$$
后者衡量的是跳量在中心周围的分散程度，并不是所有中间格的总长度。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 设 $D_0^n=U_0^n-g^n$，并对 $1\le j\le N-1$ 设 $D_j^n=U_j^n-U_{j-1}^n$。第 $0$ 格更新后减去新的入口值，得到
$$
D_0^{n+1}=(1-\nu)D_0^n+g^n-g^{n+1}.
$$
对 $1\le j\le N-1$，相邻两格的更新式相减，得到 $D_j^{n+1}=(1-\nu)D_j^n+\nu D_{j-1}^n$。两条式子取绝对值后相加，因 $0\le\nu\le 1$，有
$$
B^{n+1}
\le (1-\nu)B^n+\nu\sum_{j=0}^{N-2}|D_j^n|+|g^{n+1}-g^n|
=B^n-\nu|D_{N-1}^n|+|g^{n+1}-g^n|.
$$
$N=1$ 时中间的求和为空，$D_{N-1}^n=D_0^n$，仍适用。从第 $0$ 步累加到第 $n-1$ 步，得
$$
B^n+\nu\sum_{\ell=0}^{n-1}|D_{N-1}^{\ell}|
\le B^0+\sum_{\ell=0}^{n-1}|g^{\ell+1}-g^\ell|.
$$
特别地，固定入口值时，计入入口跳跃的 $B^n$ 不增；这与例 4.6 中只数内部跳跃的变差增加并不矛盾。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

每个输出格值都是输入格值的非负线性组合，所以逐格保序。两个变化格更新后的和仍为 $U_1+U_2$，另两格不变，因此加权总和守恒。给两组输入选一个包含所有分量的闭区间 $J$；凸组合保证 $G_\theta$ 将 $J^4$ 映入自身，于是可用定理 3.4，得到离散 $L^1$ 不扩张。

对题设的 $U$，原变差为 $2$。更新得到 $(0,\theta,1-\theta,1)$，周期变差为
$$
1+2\theta+|1-2\theta|=
\begin{cases}
2,&0\le\theta\le 1/2,\\
4\theta,&1/2<\theta\le 1.
\end{cases}
$$
所以恰在 $\theta>1/2$ 时变差增加。命题 4.2 中失效的是与平移交换的那一步。这里 $SU=(1,0,0,1)$，故 $(G_\theta SU)_2=0$，但 $(SG_\theta U)_2=\theta$。更新挑出固定的一对格来混合，平移后再更新并不等于更新后再平移。因此，虽然 $U$ 与 $SU$ 的距离经同一步更新不会增加，却不能把更新后的这个距离当成 $h\operatorname{TV}_h(G_\theta U)$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** $k=\alpha$ 时 $\eta_k(v)=v-\alpha$、$Q_k(a,b)=G(a,b)-f(\alpha)$。定理左侧就是原守恒更新移项得到的零，界面常数 $f(\alpha)$ 抵消。$k=\beta$ 时 $\eta_k(v)=\beta-v$、$Q_k(a,b)=f(\beta)-G(a,b)$，所以左侧是上一守恒式的相反数，仍为零。若 $k<\alpha$ 或 $k>\beta$，对所有 $v\in I$，$\eta_k(v)$ 是斜率固定为 $+1$ 或 $-1$ 的仿射函数，$q_k(v)$ 是同一个符号乘以 $f(v)-f(k)$。常数乘以测试函数的时间或空间导数后积分为零，因为测试函数的时间支撑紧而空间周期。所以连续弱等式给出熵不等式，甚至取等。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 右界面通量 $G(1,-1)$ 取 $[-1,1]$ 上的最大值 $1/2$；左界面 $G(-1,1)$ 取最小值 $0$。故 $U_j^+=1-\frac12(\frac12-0)=3/4$。$Q_0(1,-1)=G(1,0)-G(0,-1)=\frac12-\frac12=0$，$Q_0(-1,1)=G(0,1)-G(-1,0)=0-0=0$。因此左侧为 $|3/4|-|1|=-1/4$。判据确实适用：命题 3.5 在此给 $\lambda\max_I|f'|=1/2\le1$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 令 $a=U_{j-1}$、$b=U_j$，则 $U_j^+=(1-\nu)b+\nu a$。界面项为 $\nu(\eta(b)-\eta(a))$。整个左侧因此等于
$$
\frac{((1-\nu)b+\nu a)^2-(1-\nu)b^2-\nu a^2}{2}
=-\frac{\nu(1-\nu)}2(b-a)^2 .
$$
当且仅当 $\nu=0$、$\nu=1$ 或 $a=b$ 时取等。对 $0<\nu<1$，两格哪怕处在同一符号一侧，只要格值不同，严格凸二次熵也会减少；这与绝对值熵在同一侧的仿射性质不同。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 更新为 $U_j^+=U_j-\frac14(U_{j+1}-U_{j-1})$，按周期依次得到 $(1/4,-1/4,3/4,5/4)$。总量仍为 $2$，但熵量从 $2$ 增至 $5/2$。定理 5.2 的局部更新不满足对右邻值非减：把右邻值提高 $\delta>0$ 会使更新值减少 $\delta/4$。周期守恒与对角通量一致性都还在，它们不足以阻止这次增熵。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 固定 $a,b,k\in I$。设 $b\ge a$；这时两个截断映射都单调，所以两项增量的绝对值可去掉。又因 $(z\vee k)+(z\wedge k)=z+k$，增量之和等于 $b-a$。$b<a$ 时换序即得
$$
|(b\vee k)-(a\vee k)|+|(b\wedge k)-(a\wedge k)|=|b-a|.
$$
利用这条恒等式，$|Q_k(a,b)-q_k(a)|=|Q_k(a,b)-Q_k(a,a)|\le M|b-a|$。每个固定时刻对应第 $n$ 层，在空间积分得到
$$
\int_0^L |Q_k(u_h(t,x),u_h(t,x+h))-q_k(u_h(t,x))|\,\mathrm dx
\le Mh\sum_j|U_{j+1}^n-U_j^n|\le MhV.
$$
对 $t\in(0,T)$ 积分，得到 $MThV$。该估计直接度量界面熵通量与单格物理熵通量的差，不需要预先知道极限 $u$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** $0\le\xi\le L/2$ 时，平移前后的半圆弧各有一段长度 $\xi$ 不重合，所以 $\|v(\cdot+\xi)-v\|_1=2\xi$。对 $L/2\le\xi\le L$，周期性把 $\xi$ 平移视为 $-(L-\xi)$，范数为 $2(L-\xi)$。综上精确式为 $2\min\{\xi,L-\xi\}$。一圈有两个大小为 $1$ 的跳跃，故平移上界是 $2\xi$；恰在 $0<\xi\le L/2$ 的正位移上取等。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 每个粗格的一半为零、一半为一，所以 $P_2v\equiv 1/2$，处处的绝对误差为 $1/2$，积分为 $1/2$。周期跳量之和为 $4$，引理的上界是 $\delta V=\frac12\cdot4=2$。推导中允许两个点跨任何粗格边界，并把值差按整段经过的绝对跳量来估计，会同时忽略格的配对限制和跳量相消。这个界只需在所有满足统一变差限制的阶梯函数上成立，不是对单个数据的精确公式。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 对所有 $m,t$ 都有 $|w_m(t,x)|=1$，时间平移差为零。若 $p<m$，则每个 $v_p$ 的单元被 $v_m$ 分成偶数个交替的子格，后者的值在一半长度上与该粗格值不同。故 $\|v_m-v_p\|_1=2\cdot L/2=L$。两两保持正距离排除了任何 Cauchy 子列。每个界面的跳量为 $2$，连周期端点一起共 $2^m$ 个，故 $\operatorname{Var}_{\mathrm{per}}(v_m)=2^{m+1}$。这里没有统一的空间变差界，单靠有界性和时间平稳无法弥补。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 写 $t=n\tau+\sigma$、$0\le\sigma<\tau$。在 $n\tau$ 时两份曲线都把各自初值平移了 $nh$，故误差为 $\|v_h^0-v_0\|_1\le hV$，其中 $V=\operatorname{Var}_{\mathrm{per}}(v_0)$。到 $t$ 时，$u_h$ 未变，真实解多平移了 $c\sigma<h$，由第 6.1 节多出的 $L^1$ 差至多 $c\sigma V\le hV$。相加得界。若初值跳点都落在格界上，$v_h^0=v_0$ 几乎处处，第一项为零，因子 $2$ 可改为 $1$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 初值单元平均是 $L^1$ 收缩：在每格，格宽乘两份平均值差的绝对值，不大于该格中原函数绝对差的积分。故初始重构的距离不超过 $\|v_0-z_0\|_1$。两份网格解每一步使用同一个保序守恒更新，在同一状态区间内满足定理 3.4；逐步迭代的离散 $L^1$ 距离仍由初始距离控制。对任一 $t$，采用同一网格的离散时间层，空间重构后的距离恰是该层的离散距离。定理 6.2 让两份重构都以 $L^1$ 趋向自己的极限，所以取极限后不等式保留。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 当 $\lambda=1$，一步特征向左走恰好 $a\tau=h$。对 $j\ge2$，$I_j$ 整体回移为 $I_{j-1}$，故在 $t_{n+1}$ 的精确平均等于前一格在 $t_n$ 的精确平均，和式（7.4）一致。对第一格，细追踪至左边界时所用的入口时间是 $s=t_{n+1}-x/a$。当 $x$ 由 $0$ 到 $h$，$s$ 由 $t_{n+1}$ 到 $t_n$，故
$$
\frac1h\int_0^h g(t_{n+1}-x/a)\,dx
=\frac{a}{h}\int_{t_n}^{t_{n+1}}g(s)\,ds=g^n .
$$
以上都是可积函数的积分换元；结合初始平均，归纳得到每一步精确。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 有 $\lambda=a\tau/h=1/2$，所以
$$
U^{n+1}=(\tfrac12\cdot2+\tfrac12\cdot3,\quad
          \tfrac12\cdot0+\tfrac12\cdot2,\quad
          \tfrac12\cdot1+\tfrac12\cdot0)=(5/2,1,1/2).
$$
原总量是 $3$，新总量是 $4$。由式（7.5），变化为 $a\tau(g^n-U_3^n)=(1/2)(3-1)=1$，相符。速度向右，右边界所见的旧步通量来自最后一个单元内侧，已由 $U_3^n$ 给出，不用从外面指定值。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 将式（7.6）从 $n=0$ 加到 $N-1$，各中间状态的 $L^1$ 量相消，且初始差为零，故
$$
h\sum_j|\delta_j^N|+a\tau\sum_{n=0}^{N-1}|\delta_J^n|
\le a\tau\sum_{n=0}^{N-1}|g^n-\tilde g^n|
\le a\int_0^{t_N}|g(t)-\tilde g(t)|\,dt .
$$
最后一步对各时间平均用三角不等式。抛掉出口累积项，就得到题求的 $L^1$ 差上界；保留它则还可约束两解已从右端流走的差异。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 当 $x>3/4$ 来自初值，取 $1$。当 $x<3/4$ 来自入口，访问时刻是 $3/4-x$；它大于 $1/2$ 等价于 $x<1/4$，此时取 $2$，而 $1/4<x<3/4$ 时取 $0$。总量是 $2(1/4)+1(1/4)=3/4$。初始总量为 $1$，入口到 $t=3/4$ 的累积量为 $2(3/4-1/2)=1/2$；出口 $x=1$ 在此前仍只读初值 $1$，故累计流出 $3/4$。质量账 $1+1/2-3/4=3/4$，与直接积分一致。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 时刻 $t_n$ 的第一格精确平均为 $A_1^n=h/2-at_n$，入口平均是 $g^n=-a(t_n+\tau/2)$。因此更新时扣掉
$\lambda(A_1^n-g^n)=\lambda h(1+\lambda)/2$，而精确的一步平均恰少 $a\tau=\lambda h$。数值减精确的单步误差为 $\lambda(1-\lambda)h/2$。内部格的相邻平均差正好是 $h$，故内部更新精确。第一格虽有局部 $O(h)$ 偏差，乘以单元长度后只是该步 $O(h^2)$ 的 $L^1$ 量（固定 $\lambda$）；累加有限时间内的 $O(h^{-1})$ 步，在稳定性保证下仍能趋于零。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 周期差分为 $(-2,1,2,-1)$，故 $s=(0,1,0,-1)$。代入式（8.1），其斜率差项的系数为 $\lambda(1-\lambda)/2=1/8$，得到
$$
U^+=\left(\frac78,\frac38,\frac{17}8,\frac{21}8\right).
$$
两组数据之和都为 $6$（若总量乘单元宽度则同为 $6h$）。初始总变差是 $2+1+2+1=6$；更新后依次以周期前邻作差，绝对值和为 $(14+4+14+4)/8=9/2$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 令 $d_j=d>0$。上界在 $s_j/d=1$、$s_{j-1}/d=0$ 时实现，例如取 $d_{j+1}=d,\ d_{j-1}=-d$。下界在两比值互换时实现，可取 $d_{j-1}=d,\ d_{j+1}=-d$。分别代入证明中的 $\alpha_j$，得 $\lambda[1+(1-\lambda)/2]$ 和 $\lambda[1-(1-\lambda)/2]$。若 $\lambda=1$，式（8.1）的斜率项系数为零，更新只是把左邻平移进来，故不依赖任何限幅决定。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 记提高一格后的输入为 $V$，其它格与 $U$ 相同。由例 8.2，输出差在第 $j$ 格为 $V_j^+-U_j^+=-\lambda(1-\lambda)/4$。又两格式都保总量，$V^+-U^+$ 的所有分量之和为 $V-U$ 的分量和 $1/2$。任意实向量的绝对值和等于有符号和再加两倍负部分质量。因此
$$
\|V^+-U^+\|_{\ell^1}\ge\frac12+2\frac{\lambda(1-\lambda)}4
=\frac12+\frac{\lambda(1-\lambda)}2 .
$$
对 $0<\lambda<1$ 严格大于初始的 $1/2$，已经足够否定两解收缩。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 设仿射函数为 $w(x)=A+Bx$，则单元平均等于中心值，相邻差恒为 $Bh$。minmod 对两个相等的输入返回该值，包括 $B=0$ 情形，故 $s_j=s_{j-1}=Bh$，斜率差消掉。式（8.1）给 $U_j^+=U_j-\lambda Bh$。精确解是平移 $\lambda h$，对仿射函数恰减去常数 $B\lambda h$，于是平均值也相同。只要初始仿射段覆盖所需重构和回溯的位置，就不要求周期其它地方也是仿射函数。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 设本格为 $j$，平均 $U_j=-h^2/12$，两邻格均为 $-13h^2/12$，左边再一格为 $-49h^2/12$。因此 $d_j=h^2,\ d_{j+1}=-h^2,\ d_{j-1}=3h^2$，有 $s_j=0$、$s_{j-1}=h^2$。式（8.1）更新为 $-h^2/12-\lambda(1+\lambda)h^2/2$。精确平移是将 $w(x)$ 改为 $-(x-\lambda h)^2$ 再在 $[-h/2,h/2]$ 平均，给 $-h^2/12-\lambda^2h^2$。数值减精确为 $-\lambda(1-\lambda)h^2/2$，在固定 $0<\lambda<1$ 下是二阶大小的一步误差，而不是命题 8.3 对平滑单调区得到的 $O(h^3)$。

</div>
