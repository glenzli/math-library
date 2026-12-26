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

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** 三个局部系数为 $(1/2,1/4,1/2)$。用周期上一格更新，得 $U^+=(2,3/2,3)$。旧质量为 $0+2\cdot2+4=8$，新质量为 $2+2(3/2)+3=8$。旧总变差按周期为 $|0-4|+|2-0|+|4-2|=8$，新总变差是 $|2-3|+|3/2-2|+|3-3/2|=3$；不乘格宽。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** $V^+=0$，而 $U^+=(0,3/4,1/2)$。不加权距离从 $1$ 变成 $3/4+1/2=5/4$。加权距离则从 $2$ 变到 $2(3/4)+1/2=2$。这里差没有混合正负，故加权距离等于守恒质量，允许刚好取等，不要求严格下降。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** $\nu=(3/2,3/4,3/2)$，更新得到 $(-1/2,3/4,0)$。质量是 $-1/2+2(3/4)=1$，仍等于初始 $1$；但首格变负，加权绝对值之和变成 $1/2+2(3/4)=2$，而原值为 $1$。质量依靠通量抵消保留，正性和收缩还需要系数非负。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** 由
$$
((1-s)a+sb)^2=(1-s)a^2+sb^2-s(1-s)(a-b)^2
$$
取 $s=\nu_j,a=U_j,b=U_{j-1}$，再乘回 $h_j$。前两项在周期求和等于旧平方熵，因为 $h_j\nu_j=d$ 是每格同一个常数。第三项正是所求差。在 CFL 且 $d>0$ 时，被扣去的各项非负；等号恰在每个 $\nu_j<1$ 的界面都有 $U_j=U_{j-1}$ 时成立，而 $\nu_j=1$ 的项没有附加约束。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** 两格中心相隔 $3h/2$，相邻平均值差 $9h/2$，本格 $\nu_j=1/4$，故数值上减少 $9h/8$。精确减少 $md=3h/2=12h/8$，所以数值减精确为 $3h/8>0$。$\tau=d/a=h/(2a)$，相除得到 $3a/4$，并不随 $h$ 减小而趋零。这是在式 (9.4) 给定的局部仿射情形下的现象。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 一次 Euler 得 $Y=(2,3/2,3)$。再更新，首格用 $1/2$ 的邻值，得 $5/2$；第二格为 $(3/4)(3/2)+(1/4)2=13/8$；末格为 $(3+3/2)/2=9/4$。与初始取平均给出 $S_2(U)=(5/4,29/16,25/8)$。代入加权质量，$5/4+2(29/16)+25/8=8$，也可从每级守恒立即得到。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 记两组初始距离为 $d_0$，第一阶段距离 $d_1\le d_0$。第二级相减后用三角不等式和 Euler 收缩，得 $d_2\le(3/4)d_0+(1/4)d_1\le d_0$。最后同理 $d_3\le(1/3)d_0+(2/3)d_2\le d_0$。每个状态都从凸集中的状态用 Euler 及凸组合生成，因此可以在每一级合法应用 Euler 的两解条件；相同理由也保护非负性。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** $\nu=3/2$ 时式 (10.3) 的系数分别为 $1-3/2+9/8=5/8$、$3/2-9/4=-3/4$、$9/8$。三格里三个移位位置互异，取单位脉冲就有下游一格读到 $-3/4$。三个系数之和 $5/8-6/8+9/8=1$，故它破坏正性但不破坏总质量。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 记 $e=1+z$ 为一次 Euler 的乘子，则 $S_2$ 的乘子为 $(1+e^2)/2=1+z+z^2/2$，首次与指数在三次项不匹配。第三级法的中间乘子为 $3/4+e^2/4$，末式给 $1/3+(2/3)e(3/4+e^2/4)=1+z+z^2/2+z^3/6$，第一个缺项是 $z^4/24$。这项测试能检查线性阶数；一般非线性阶数不能单靠这个测试得到，需验证 (10.2) 的两个三次项。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 对 $\nu=1$，一次 Euler 为 $S$，将任一基向量移到下一个基向量；两次则移到再下一处。二级法给 $\tfrac12U+\tfrac12S^2U$，两个脉冲所在格不同，故产物在两格各有 $1/2$，不是单个单位脉冲。有限个脉冲组成的集合不凸；在包含它们的凸包（非负、和为一的单纯形）内，定理并未失效。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** 两边阻力项为 $1/2$ 和 $1/4$，所以 $\tau_\sigma=2/(3/4)=8/3$，$Q_{K,L}=(8/3)\cdot3=8$。左段给 $U_\sigma=3-(1/2)\cdot8/(2\cdot1)=1$；右段给 $U_\sigma=0+1\cdot8/(2\cdot4)=1$。一个面值确实同时承担两边通量。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 左格平衡为 $U_1-U_2+2(U_1-1)=0$，右格为 $U_2-U_1+U_2=0$，即 $3U_1-U_2=2$、$2U_2=U_1$。所以 $U_1=4/5,U_2=2/5$，左向右流量 $2/5$。左边界外向通量为 $-2/5$，右边界外向为 $2/5$；入、出及公共面传递均相同，两个格各自收支为零。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** 设 $U_2=0$，第一格给 $2(U_1-U_2)=2$、第三格给 $U_3-U_2=1$，故 $U=(1,0,1)$。第二格两面外向和为 $-2-1=-3$，如所要求。总源为零所以并无矛盾；等体积零均值要求减去均值 $2/3$，得到 $(1/3,-2/3,1/3)$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** $\nabla u=(0,1)$，故真流量 $-a|\sigma|\nabla u\cdot n=0$。但 $(U_L-U_K)=(0,1)\cdot(1,1)=1$，任何正 $\tau_\sigma$ 都给 $Q_{K,L}=-\tau_\sigma\ne0$。格心差包含切向位移造成的浓度差，改用另一正的谐均或距离因子不能把它除掉。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 无解。第一分量的两格源量和为一、第二分量为负一，各自都不为零。加起来虽为零，但两个分量之间没有通量，组内公用面又抵消；所以必须分别满足源量和为零。当两组分别相容时，每组各有一个可加的常数，不只是一个共同自由常数。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 初始两格向量为 $(1,0)$，初始向右流量为三，所以一步得 $(1-3h,3h/2)$。当 $h=1/4$，得 $(1/4,3/8)$，均非负；当 $h=1/2$，得 $(-1/2,3/4)$，第一格为负。两情形的体积加权和都为一，说明质量账通过不能替代保正检查。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 取半步时，方程为 $\begin{pmatrix}5/2&-3/2\\-3/2&7/2\end{pmatrix}U^1=(1,0)^{\mathsf T}$，行列式 $13/2$，得 $U^1=(7/13,3/13)$。加权量 $7/13+2(3/13)=1$。两格连通且无流，最后共同值为 $1/(1+2)=1/3$，不是两个初始格值的普通平均 $1/2$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 记 $W=U_1-U_2$。两个显式标量式一减，得 $W^{n+1}=W^n-h\tau(1/m_1+1/m_2)W^n$。隐式的扩散项在新步，故相减给 $W^{n+1}=W^n-h\tau(1/m_1+1/m_2)W^{n+1}$，解出所需倒数。零均值时 $U_1=m_2W/(m_1+m_2)$、$U_2=-m_1W/(m_1+m_2)$，故能量比为
$$
\frac{\tau W^2}{m_1m_2W^2/(m_1+m_2)}=\tau(1/m_1+1/m_2),
$$
正是 $\lambda$。小步例 $h=1/4$ 时 $h\lambda=9/8$，显式差值倍率 $-1/8$，确有变号；变号不意味着任何格子为负，只是两格谁大谁小交换了。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 矩阵与练习 12.2 相同，右端改为 $(1/2,-1/2)^{\mathsf T}$。解得 $(2/13,-1/13)$，加权和确实为零，和 (12.3) 一致。非负保序结论要求非负输入与非负右端，这里第二源量为负，因此出现负值不构成反例。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** $(1+2h)U^{n+1}=U^n+2hg$，故稳态为 $g$，偏差更新 $U^{n+1}-g=(U^n-g)/(1+2h)$。除非已经到稳态，否则一格会与边界交换物质，原始浓度总量并不守恒。无流边界守恒结论不适用于给定边界浓度的情形。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 此时 $\Psi=0$。设两段长度为 $h_1,h_2$、扩散系数为 $D_1,D_2$，则
$$
J=\frac{u_L-u_R}{h_1/D_1+h_2/D_2}.
$$
两段各贡献长度除以导通率的阻力；等效扩散率为 $(h_1+h_2)/(h_1/D_1+h_2/D_2)$。这是长度加权的调和平均，不是算术平均：例如等长度且 $D_1=1,D_2=3$，等效值为 $3/2$ 而不是 $2$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** $B(P)=\log2$、$B(-P)=2\log2$，所以 $J=(\log2)(2u_L-u_R)$，恰在 $u_R=2u_L$ 时为零。中心通量对所给数据为 $(3/2)\log2-1$，并非零（严格为正，可由 $\log2=\int_1^2 dx/x>2/3$，对严格凸函数 $1/x$ 用区间平均得到）。中心通量在这个有限 Péclet 数上未保持真实的零通量剖面。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 取 $u_L=0,u_R=1$。当 $P>2$，$J_{\rm c}=a/2-D/h>0$，于是左格的体积乘导数为 $-J_{\rm c}<0$，左格由零变负。拟合通量却给 $J=-DB(P)/h<0$，右格正好向左格搬运物质；一般正性由两点系数的严格符号和定理 13.3 得到。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 写 $\ell=\log2$，则全段 $P=2\ell$，但分母为
$$
\int_0^1 2^{-x}dx+\frac12\int_1^2 2^{-x}dx
=\frac{1}{2\ell}+\frac{1}{8\ell}=\frac{5}{8\ell}.
$$
所以 $J=(8\ell/5)(u_L-u_R/4)$。若仍保持 $a/D=\ell$ 而把第二段扩散系数改为 $1$，$P$ 不变，第二段积分却翻倍，从而通量改变。$P$ 只决定零通量的端值比例，分母还控制传输的速率。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 展开一步，$u_i$ 自身的系数为 $1-\Delta t(\beta_{i-1}+\alpha_i)/m_i$；其他进入这行的系数非负。因此条件充分，若该系数负，取只有这一格为正的初态便使下一步此格为负，给必要性。在质量坐标上，该步矩阵为 $I+\Delta t K$，各列和仍为 $1$；在条件下逐元非负，所以用与定理 13.3 相同的列和估计，即得加权 $\ell^1$ 不放大。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 第十三章给出零通量的比例 $u_{i+1}/u_i=e^{P_i}$，所以绕一周的比值乘积须为 $1$，等价于 $\sum_iP_i=0$。反向从任意正的起始浓度逐边乘比值，就得到正的周期零通量态。匀漂移且网格周期时，若 $a\ne0$，有 $\sum P_i=aL/D\ne0$（$L$ 为总长度且 $D$ 常数）。但常浓度给所有格面相同的通量 $a u$，进入和离开各格的量相减为零。因此它是定常态，但有恒定环流。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 差的导数为 $-c(1/\pi_1+1/\pi_2)(v_1-v_2)$，故衰减率 $\lambda=c(1/\pi_1+1/\pi_2)$。对加权均值为零的 $w$，写差 $\Delta=w_1-w_2$，则 $w_1=\pi_2\Delta/(\pi_1+\pi_2)$、$w_2=-\pi_1\Delta/(\pi_1+\pi_2)$。于是 $\sum_i\pi_i w_i^2=\pi_1\pi_2\Delta^2/(\pi_1+\pi_2)$，边能量为 $c\Delta^2$，Rayleigh 商正是 $\lambda$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 令 $w^j=v^j-\bar v$，在更新式上乘 $w^{n+1}$ 并加和。若 $\|w\|_\pi^2=\sum_i\pi_i w_i^2$，逐边配对得到
$$
(w^n,w^{n+1})_\pi
=\|w^{n+1}\|_\pi^2+h\sum_{\{i,j\}}c_{ij}(w_i^{n+1}-w_j^{n+1})^2
\ge(1+h\lambda_*)\|w^{n+1}\|_\pi^2 .
$$
这里 $w^{n+1}$ 加权均值零，由质量守恒。再用 Cauchy–Schwarz 得 $\|w^{n+1}\|_\pi\le\|w^n\|_\pi/(1+h\lambda_*)$（若新范数为零则自动成立），平方即得。这是平方能量的估计，熵的离散不等式来自另一条凸性论证。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 乘第 $i$ 格方程以 $p v_i^{p-1}$，求和得到
$$
\frac{d}{dt}\sum_i\pi_i v_i^p=
-p\sum_{\{i,j\}}c_{ij}(v_i-v_j)(v_i^{p-1}-v_j^{p-1})\le0,
$$
因 $v^{p-1}$ 在非负半轴递增。即便取 $p\to\infty$ 得到的也是 $v_i=u_i/\mu_i$ 的最大值，不是带着空间变化的 $\mu_i$ 的 $u_i$ 最大值。下一题给出后者严格增长的例子。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** $c=(\int_0^{\log2}e^x dx)^{-1}=1$，$\mu=(1,1/2)$，所以 $\pi=(1,1/2)$。初始比值是 $(1,2)$，总量 $S=2$，平衡比值 $\bar v=4/3$。差值由习题 14.2 以速率 $3$ 衰减，从而
$$
v_1(t)=\frac43-\frac13e^{-3t},\qquad
v_2(t)=\frac43+\frac23e^{-3t},
\qquad
u_1(t)=v_1(t),\quad u_2(t)=\tfrac12v_2(t).
$$
平衡浓度为 $(4/3,2/3)$。对任意正时间，左格浓度已大于初始最大值 $1$，但两格比值始终在 $[1,2]$ 内，质量也一直为 $2$。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**习题 15.1 解。** 展开平方差，$\sum_{i<j}(f_i-f_j)^2=N\sum_i(f_i-\bar f)^2=N^2\operatorname{Var}_\pi(f)$。每条边同系数 $c$，故任意非常向量的 Rayleigh 商均为 $cN^2$。对零均值模，式（15.1）的右侧等于 $c(\sum_jf_j-N f_i)=-cN f_i$；再除以权重 $1/N$ 得 $\dot f_i=-cN^2f_i$，和谱隙完全一致。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**习题 15.2 解。** 三个余弦模可取 $(1,1,1)$、$(1,0,-1)$、$(1,-2,1)$，负生成元是九倍的三点链 Laplacian。依次作用给本征值 $0,9,27$，故谱隙九。在任一条边上，跨过该边的点对只有一对相邻和一对相隔两格，每对权都为 $1/9$，阻力分别 $1/3,2/3$；故 $G=(1/9)(1/3+2/3)=1/9$，此例的路径下界正好取到九。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**习题 15.3 解。** 每个链路径阻力不超过 $2+\varepsilon^{-1}$；每条边跨越的左、右点对权之和是两侧质量的乘积，不超过 $1/4$，故 $G\le(2+\varepsilon^{-1})/4$，下界给 $\lambda\ge4\varepsilon/(1+2\varepsilon)$。取 $U$ 为左两格，$\pi(U)=1/2$、唯一跨边系数 $\varepsilon$，式（15.4）给 $\lambda\le4\varepsilon$。除以 $\varepsilon$ 后夹逼得到四。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**习题 15.4 解。** 方差是关于常数 $b$ 的最小值 $\operatorname{Var}_\pi(f)=\min_b\sum_i\pi_i(f_i-b)^2$。将实现旧方差的 $b$ 代入新方差并用权界，得 $\operatorname{Var}_{\pi'}(f)\le M\operatorname{Var}_{\pi}(f)$，不要求两个最小点相同。新能量至少为 $\beta$ 倍旧能量，故每个非常向量的新商至少是其旧商的 $\beta/M$ 倍，取下确界得到所求。若强行减去同一个平均值，可能就没有得到其中一份真正的方差。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**习题 15.5 解。** 由 Cauchy–Schwarz，
$$
d_{\rm TV}(p(t),\pi)=\tfrac12\sum_i\pi_i|r_i(t)-1|
\le\tfrac12\sqrt{\operatorname{Var}_\pi(r(t))}
\le\tfrac12 e^{-\lambda t}\sqrt{\operatorname{Var}_\pi(r(0))}.
$$
末步用平方起伏按 $e^{-2\lambda t}$ 衰减。若 $U=\sqrt{\operatorname{Var}_\pi(r(0))}\le2d$，不必等待；否则 $t\ge\lambda^{-1}\log(U/(2d))$ 即充分。使用路径得到的谱隙下界替换 $\lambda$ 仍安全，只会让等待时间估计更保守。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**习题 16.1 解。** 两数不等时，Cauchy–Schwarz 的两个因子在正长度区间上不成比例，故严格不等；两数相等时两侧都为零。设 $a=b(1+\varepsilon)$，则左侧 $(a-b)(\log a-\log b)=b\varepsilon\log(1+\varepsilon)=b\varepsilon^2+O(\varepsilon^3)$；右侧 $4b(\sqrt{1+\varepsilon}-1)^2=b\varepsilon^2+O(\varepsilon^3)$。因此沿非零扰动趋于零时，两边的比趋于一。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**习题 16.2 解。** 两格差在式（15.1）中按 $4c$ 衰减，所以谱隙 $4c$，$M=2$，给 $\alpha=8c/(2+\log2)$。对所给状态，
$$
H=\tfrac12[(1+\delta)\log(1+\delta)+(1-\delta)\log(1-\delta)]
 =\delta^2/2+O(\delta^4),
$$
而 $\mathcal D=c(2\delta)\log[(1+\delta)/(1-\delta)]=4c\delta^2+O(\delta^4)$。两者比趋于 $8c=2\lambda$，大于式（16.2）给的保守全局速率。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**习题 16.3 解。** 正差只在第一格，所以全变差是 $0.3$。合并成第一格与其余格后，下界为 $0.6\log2+0.4\log(4/7)\approx0.1920$。完整熵是 $0.6\log2+0.1\log(1/3)+0.3\log(3/4)\approx0.2197$。分组 Jensen 保证前者不超过后者；二项下界又不小于 $2(0.3)^2=0.18$。数值只用来核对，两重不等式的方向来自公式。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**习题 16.4 解。** 初始 $r_i=1/\pi_i$，其他密度零，故 $H_0=\log(1/\pi_i)$。任意 $t\ge0$ 有 $d_{\rm TV}\le\sqrt{H_0/2}\,e^{-\alpha t/2}$；取
$$
t\ge \max\!\left\{0,\ \alpha^{-1}\log\frac{H_0}{2\varepsilon^2}\right\}
$$
即充分。初态可能有许多零格并无问题，因为 $r\log r$ 在零取连续值，正时间的耗散估计延至起点。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**习题 16.5 解。** 逐步代入给 $H_k\le H_0\prod_{j<k}(1+\alpha h_j)^{-1}$。对 $0\le h\le h_{\max}$，凹函数 $\log(1+\alpha h)$ 位于连接零与 $h_{\max}$ 的弦以上，所以
$$
\sum_{j<k}\log(1+\alpha h_j)
\ge \frac{\log(1+\alpha h_{\max})}{h_{\max}}\sum_{j<k}h_j .
$$
取负并指数化即给物理时间的指数界，速率是 $\log(1+\alpha h_{\max})/h_{\max}$。若只写步数而步长可以趋零，则步数不能替代已经推进的时间。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 宽度按 (17.2) 变为 $(5/4,1/2,5/4)$。面相对速度依序为 $0,-1/2,1/2,0$。第一内面从第二格取值，通量为 $-1$；第二内面也从第二格取值，通量为 $1$。故三格新质量依次为
$$
(1+1/2,\,2-(1-(-1))/2,\,3+1/2)=(3/2,1,7/2).
$$
接着除以新宽度得到 $(6/5,2,14/5)$。新质量和为 $6$，等于旧质量和。中格虽然损失一半质量，但其宽度也缩小一半，平均值仍为 $2$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 若误令所有通量为零，新质量仍是 $(2,2,2)$，所以总质量仍为 $6$。但是除以 $(5/4,1/2,5/4)$ 得新平均 $(8/5,4,8/5)$，不再恒定。几何账已经改变了单元的涵盖区域；通量没有包含移动格面扫过物质的部分，因此不是 (17.2) 对应的自由流保持更新。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 相对速度 $a-w=2$，宽度没有变化，(17.1) 简化成 $u_i^{n+1}=-(1/2)u_i^n+(3/2)u_{i-1}^n$。给原第一格为 $1$、其余为零，得到 $(-1/2,3/2,0)$。总质量仍为 $1$，但第一格为负。CFL 要求 $\Delta t(a-w)\le1$，实际是 $3/2>1$；宽度始终为正不能代替限制每格向外传出的量。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 右面扫过 $\int_0^{1/4}2t\,dt=1/16$，新宽度 $17/16$，所以正确的一步面速度是 $(1/16)/(1/4)=1/4$。常态下左通量零、右通量为 $-w$，新质量 $1+\Delta t w=17/16$，平均仍为 $1$。误用初速度零，得到质量 $1$、平均 $16/17$；误用末速度 $1/2$，得到质量 $9/8$、平均 $18/17$。后两种都没有使 $\Delta t w$ 等于真实扫过的宽度。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 旧加权平方熵为 $1+4+9=14$。新值及宽度来自习题 17.1，所以
$$
(5/4)(6/5)^2+(1/2)2^2+(5/4)(14/5)^2=68/5,
$$
下降 $2/5$。不计新宽度会算出 $(6/5)^2+4+(14/5)^2=332/25$，与 $68/5$ 不同。这个例子中无权和也下降，但它不对应单元积分，定理不对它给出这条保证；Jensen 证明使用的正是体积行、列和。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 新第一格各交叠旧两格一单位长，故平均 $(2+5)/2=7/2$。新第二格与旧第二格交叠长度一，平均 $5$。总质量从 $1\cdot2+2\cdot5=12$ 变为 $2\cdot(7/2)+1\cdot5=12$。旧平方熵是 $54$，新平方熵 $2(7/2)^2+25=99/2$，差 $9/2$。唯一发生混合的第一格中，两旧值离新均值分别为 $-3/2,3/2$；按 (18.3) 两项各乘长度一，总计正是 $9/2$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 新第 $i$ 格与旧第 $i$ 格交叠长度 $3/4$，和旧第 $i+1$ 格交叠长度 $1/4$，末格按周期回到首格。因此 $u_i^+=(3/4)u_i^-+(1/4)u_{i+1}^-$。所给数据相邻反号，变成 $(1/2,-1/2,1/2,-1/2)$。旧平方熵为 $4$，新为 $1$，损失 $3$。也可逐新格算 $ (3/4)(1/2)^2+(1/4)(3/2)^2=3/4$，四格相加相同。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 旧均值为 $(2,4)$。一阶交叠法在第一新格只见旧第一格，故平均仍为 $2$；第二新格有半单位旧第一格和一单位旧第二格，平均为 $(2/2+4)/(3/2)=10/3$。用斜率 $2$，两段重建都恰为 $1+2x$，故新格平均等于中点取值，分别为 $3/2,7/2$。旧总质量 $2+4=6$；一阶的新总量 $1+5=6$，精确线性的为 $(1/2)(3/2)+(3/2)(7/2)=6$。两者都保守，只有后者在此例保持仿射精确。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 旧平均平方熵为 $0+1+4=5$。换格后中间两格宽各 $1/2$、均值 $3/4,5/4$，故新平方熵是 $4+\frac12[(3/4)^2+(5/4)^2]=81/16>5$。旧格重建函数在中段平方积分为
$$
\int_{-1/2}^{1/2}(1+s)^2\,ds=1+1/12=13/12,
$$
两边贡献仍为 $0,4$，故积分平方熵为 $61/12$。比较 $81/16<61/12$，重建上的 Jensen 仍成立；但若用旧格均值的平方熵当作上界，方向即错了。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 同一几何和速度下 (17.1) 是线性的，两份结果之差就是把旧差值作一次同样推进。按 (17.4) 取 $\eta(z)=|z|$，移动后加权差至多为 $\sum_j V_j^n|u_j^n-\widetilde u_j^n|\le\sum_j V_j^n b_j$。一阶再映射由命题 18.1 同样不放大加权差，逐步合成得到要求。高阶非线性限斜率时，两份旧数据一般给出不同的重建斜率，其差未必是同一个固定的非负凸组合在旧平均差上作用；旧重建函数差的加权积分也不由旧平均差的 $L^1$ 自动界定。因此不能照搬这一证明，必须另给适用该算法的稳定性证书。

</div>

## 第十九章

[返回本章习题](19_hydrostatic_reconstruction_and_lake_at_rest_invariance.md#习题)。

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 静水数组给 $h=(3,2,0,1)$，实际水面 $\eta=(2,2,3,2)$。四个格面 $1\to2,2\to3,3\to4,4\to1$ 的共同高底依次是 $0,3,3,1$，故左右两侧的截深分别配成 $(2,2),(0,0),(0,0),(1,1)$。$p(h)=h^2$，原格压力为 $(9,4,0,1)$。先用相同截深求共同通量动量分量 $(4,0,0,1)$，再各自加原格压力与截深压力之差，得到每面左右的动量通量
$$
(9,4),\qquad (4,0),\qquad (0,1),\qquad (1,9).
$$
两处湿干面 $2\to3$ 和 $3\to4$ 都把各自湿侧完全截掉。尽管第 3 格水位写成了底高 $3$，其左右的质量通量与动量通量均为零；每个湿格的两面压力也恰好相同，水未凭空流过台阶。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 左右水面分别为 $4,5$，共同高底为 $3$，截深为 $1,2$，重构状态为 $(1,1)$ 和 $(2,-1)$。$\alpha=3$ 大于左侧 $1+1=2$ 与右侧 $1/2+\sqrt2$。故 $\mathcal G^{(h)}=(1-1)/2-3(2-1)/2=-3/2$，以向右为正，所以净水量由右向左通过这个面。两侧齐次动量通量为 $1+1/2=3/2$ 和 $1/2+2=5/2$，共同动量通量为
$$
  \mathcal G^{(q)}=\frac{3/2+5/2}{2}-\frac32(-1-1)=5.
$$
左侧补 $p(4)-p(1)=15/2$，给 $\widehat F_L^{(q)}=25/2$；右侧未截深，故 $\widehat F_R^{(q)}=5$。质量只有一份，不因侧属改变。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 平底时面上深度不改。按 $1\to2,2\to3,3\to1$ 三个方向，$\alpha=(1,0,1)$，质量通量分别为 $1/2,0,-1/2$。更新得到
$$
(h_1^{n+1},h_2^{n+1},h_3^{n+1})=(1-\Delta t,\Delta t/2,\Delta t/2).
$$
第 1 格的保正要求 $\Delta t\le1$，两旁局部条件不比它更紧。代 $\Delta t=3/2$ 得 $(-1/2,3/4,3/4)$，总水量仍为 $1$，却出现负深度。这说明守恒总量不能替代局部保正。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 加权汇总式 (19.4) 的动量分量，每一面只留下
$$
  \Delta t(\widehat F_e^{R,(q)}-\widehat F_e^{L,(q)})
 =\Delta t\big(p(h_{i+1})-p(h_i)+p(h_e^L)-p(h_e^R)\big).
$$
在周期上首两项作整体望远镜消去。给定例中 $\eta=(3,2,2)$，三个格面的截深是 $(2,1),(1,1),(2,3)$，故总动量改变量是 $\Delta t[(4-1)+(1-1)+(4-9)]=-2\Delta t$。动量受地形影响，不必守恒。质量的左右通量始终相同；它们仍在同一次汇总中逐面对消，与这条动量结论不冲突。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 中格左面高底 $1$，两侧截深都为零，所以左入通量为 $(0,1/2)$，其第二分量是补回的中格压力。中格右面高底 $0$，截得 $(1,1)$ 和 $(0,0)$，无压力修正，Rusanov 通量为 $(3/2,7/4)$。原中格 $(h,q)=(1,1)$，局部 CFL 数是 $(2/3)(1+2)/2=1$。因此
$$
 h^{n+1}=1-\tfrac23\cdot\tfrac32=0,\qquad
 q^{n+1}=1-\tfrac23(7/4-1/2)=1/6.
$$
两旁只有相邻这一面非零速度，局部 CFL 数分别为 $1/3$、$2/3$，不破坏全局弱条件。若要继续以 $h=0\Rightarrow q=0$ 的状态空间自动步进，应改用严格 CFL；它保证旧湿格不会在一步中恰排空，旧干格如果仍干，两侧邻截深也为零，动量不会被注入。

</div>

## 第二十章

[返回本章习题](20_staggered_wet_linearization_and_discrete_wave_energy.md#习题)。

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 代入 $\ell=(1,2,1)$、$\eta=(2,1,0)$ 得 $M_h=2+2+0=4$，势能为 $(4+2)/2=3$。面权重为 $(3/2,3/4)$，故动能为 $(3/2+3/4)/2=9/8$，总能 $33/8$。阻尼引出的斜率为 $-1\cdot3/2-2\cdot3/4=-3$。若动能改用 $dH$，相乘后面势能贡献 $gq_e(\eta_{i+1}-\eta_i)$ 将与 $-gH_e^2q_e(\eta_{i+1}-\eta_i)$ 配对，除非恰好 $H_e=1$ 等特殊情形，不再抵消。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 系统保持两格水位之和为零，于是 $\dot a=-q,\ \dot q=2a$，能量是 $a^2+q^2/2$。显式欧拉以旧值算斜率，给 $(1,2)$，能量从 $1$ 增至 $3$。设中点结果为 $(a',q')$，则 $a'-1=-q'/2$，$q'=a'+1$，解得 $(1/3,4/3)$。能量为 $1/9+(16/9)/2=1$。欧拉错在时间推进：半离散空间算子其实具备守恒所需的加权反对称关系。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 相位是 $\theta=m\pi/3$。交错频率为 $4\sin(m\pi/6)$，按题序是 $0,2,2\sqrt3,4$；同位中心差分频率为 $2\sin(m\pi/3)$，则是 $0,\sqrt3,\sqrt3,0$。同位方法在相邻符号交替处的中心差恰好为零，交错的邻点差却不为零。中点在虚特征值 $\mathrm i\omega$ 上的步进因子是 $(1+\mathrm i\omega\Delta t/2)/(1-\mathrm i\omega\Delta t/2)$。这里 $\omega\Delta t/2=1$，相移大小为 $2\arctan1=\pi/2$；它比精确半离散一步相移 $\omega\Delta t=2$ 小。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 用 $d_e/H_e$ 乘第二式再求和，恰有 $\dot C_h=-g\sum_e(\eta_{i+1}-\eta_i)=0$。令 $L=\sum_i\ell_i$、$J=\sum_e d_e/H_e$，写 $\eta_i=M_h/L+\widetilde\eta_i,\ q_e=C_h/J+\widetilde q_e$。带波浪的两个量都分别有加权均值零，展开 (20.3) 后交叉项消失，得
$$
 E_h=\frac{gM_h^2}{2L}+\frac{C_h^2}{2J}
     +\frac g2\sum_i\ell_i\widetilde\eta_i^2+\frac12\sum_e\frac{d_e}{H_e}\widetilde q_e^2 .
$$
所以前两项是所求最小值，只在 $\eta$ 与 $q$ 分别取所给常值时达到。固壁的内面梯度求和是 $\eta_N-\eta_1$，通常不为零，故这个流量均值并不普遍守恒。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 稳态首先由 $\dot\eta_i=0$ 得相邻面流量相同，整个周期网格的面流量为共同值 $q_*$。其次 $\dot E_h=0$，而阻尼耗散是非负面权的平方和；既然有一面 $\gamma_e>0$，$q_*$ 必为零。再代 $\dot q_e=0$ 得每个 $\eta_{i+1}-\eta_i=0$，所以水位为常数。反过来任何这种状态代入均静止。无阻尼时第一式仍要求共同流量，第二式仍要求共同水位，但共同流量可为任意常数；这正是上题守恒量 $C_h$ 所记的稳态自由度。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** $a=3,b=-2,c=4$，满足 $|b|=2\le\min(3,4)$。取 $\alpha=1,\beta=2,\gamma=0,\delta=2$，则
$$
 \alpha+\gamma+\delta=1+0+2=3,quad
 \beta+\gamma+\delta=2+0+2=4,quad
 \gamma-\delta=-2.
$$
故正交轴和斜率为负一的对角方向共同给出所需张量；相应混合二阶导系数为 $2b=-4$，没有因为方向权重非负而丢失非对角元的负号。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** 对向量 $(x,y)^{\mathsf T}$，
$$
 (x,y)A(x,y)^{\mathsf T}=x^2+4xy+5y^2=(x+2y)^2+y^2.
$$
非零向量不能使两个平方同时为零，故 $A\succ0$。然而九点要求 $|b|\le a$，此处为 $2\le1$，不成立。允许更远方向时令 $v=(1,2)$，则
$$
 vv^{\mathsf T}+e_2e_2^{\mathsf T}
 =\begin{pmatrix}1&2\\2&4\end{pmatrix}
  +\begin{pmatrix}0&0\\0&1\end{pmatrix}=A .
$$
两个方向权重均为一，给出非负精确张量表示。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 轴向模板的张量为 $e_1e_1^{\mathsf T}+e_2e_2^{\mathsf T}=I_2$；对角模板的张量为
$$
 \tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix}
 +\tfrac12\begin{pmatrix}1&-1\\-1&1\end{pmatrix}=I_2 .
$$
所以两者都局部匹配同一个扩散算子。周期格点数 $N$ 为偶数时，定义 $U_j=(-1)^{j_1+j_2}$，这个函数与模 $N$ 的索引相容，且不是常数。按任一对角方向平移，指数变化为偶数，格值不变。因此所有对角方向的平方差都为零，离散能量也为零；五点模板的轴方向平移则翻转其符号，不存在同一零能量格函数。这说明张量一致并不保证格点之间连通。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 21.1 所得权重总和为 $1+2+0+2=5$，故
$$
 2\Delta t\cdot5/h^2\le1
 \quad\Longleftrightarrow\quad
 \Delta t\le h^2/10 .
$$
在最大步长处中心权为零，两个水平方向邻点各取 $1/10$，两个竖直邻点及两个斜率负一的邻点各取 $1/5$，共六个非负权重、和为一。如果初值非负，每一步的新值都是旧值的凸组合，自然继续非负，而且不会超过初值的全局最大值。有限步迭代也保持总质量。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 令两斜方向权重和为 $s$，其可行区间为 $2\le s\le3$。轴方向长度一，对角方向长度平方为二，故
$$
 \sum_v w_v|v|^4=(a-s)+(c-s)+4s=a+c+2s=7+2s.
$$
它在区间上严格递增，最小值在 $s=2$ 取到，为 $11$。这时 $\gamma=(s+b)/2=0,\delta=(s-b)/2=2,\alpha=1,\beta=2$，恰是习题21.1的权重；这是本章余项上界所用的系数最小，并不意味着对每个具体函数的实际误差都最小。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 该张量 $a=5,b=2,c=1$，$ac-b^2=1$，所以充分条件为 $m>5/2$。取 $m=4$ 确实满足，$s=2/5$ 且 $k=1$，斜率为 $1/4,1/2$。插值权 $W_-=2,W_+=3$，实际方向权 $w_-=1/8,w_+=3/16$，竖直剩余
$$
 w_0=1-2(1/4)^2-3(1/2)^2=1/8.
$$
三条方向是 $(4,1),(4,2),(0,1)$，张量外积求和给
$$
 a=16/8+48/16=5,\quad
 b=4/8+24/16=2,\quad
 c=1/8+12/16+1/8=1.
$$
因此三权均非负且完全匹配。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** 原三个方向的权重和为 $1/18+2/9+1/18=1/3$；方向长度平方为 $37,40,1$，故四阶余项系数为
$$
 \tfrac1{18}37^2+\tfrac29 40^2+\tfrac1{18}=\tfrac{1295}{3}.
$$
将 $(6,2)$ 缩短为 $(3,1)$ 后权重变为 $8/9$，新权重和为 $1/18+8/9+1/18=1$，四阶余项系数变为
$$
 \tfrac1{18}37^2+\tfrac89 10^2+\tfrac1{18}=165.
$$
张量不变，后者的四阶余项系数更小；但权重总和更大，(21.7) 给出的充分显式时间步长界由 $3h^2/2$ 减到 $h^2/2$。缩短方向并不保证空间和时间两个方面的界同时改善。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** 取整数方向 $v=(2,3)$ 和 $w=1/4$，则
$$
 wvv^{\mathsf T}=\frac14\begin{pmatrix}4&6\\6&9\end{pmatrix}
 =\begin{pmatrix}1&3/2\\3/2&9/4\end{pmatrix}.
$$
它的行列式为零且唯一非零方向的斜率为 $3/2$，本身就是有理数，故可以与整数方向平行。无理斜率例中，每个正权整数方向也必须平行于目标的秩一方向，却不存在这样的非零整数向量，所以两情况没有矛盾。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** 两条轴方向权重均为一，条件 (21.7) 为 $4\Delta t/h^2\le1$，因此给定步长允许。四阶空间方向导
$$
 D_x^4u[e,e,e,e]=(2\pi)^4 e_1^4 e^{-4\pi^2t}\cos(2\pi x)
$$
对单位向量的绝对值不超过 $(2\pi)^4$，时间二阶导绝对值不超过 $(4\pi^2)^2$。可用
$$
 C_x=2(2\pi)^4/12=\tfrac83\pi^4,qquad
 C_t=(4\pi^2)^2/2=8\pi^4 .
$$
初始误差为零，代入 $\Delta t=h^2/4$ 得 $\|U^m-V^m\|_\infty\le(14/3)\pi^4 t_m h^2$，其中 $t_m\le T$。这是定理给出的统一上界，不是此特定 Fourier 模态的精确误差。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** $A=I_2$ 时 $s=0,\eta=1$，两个 $m$ 均满足 $m>1/2$。当 $m=1$ 时，$k=0$，按公式保留方向 $(1,0)$ 和 $e_2$，权重都是一，故四阶系数为二。当 $m'=2$ 时，按同样公式保留方向 $(2,0)$ 和 $e_2$，权重分别为 $1/4$ 和一，因而
$$
 \sum_v w_v|v|^4=\tfrac14\cdot2^4+1=5.
$$
此值反而增大。外积缩放只约束二阶矩，而四阶误差还受方向长度的额外平方因子影响，所以在不缩短方向的约定下增大 $m$ 不保证缩小空间误差界。如果将 $(2,0)$ 缩短成 $(1,0)$ 并乘四权重，则本例可恢复原模板。

</div>

## 第二十三章

[回到本章习题](23_variable_tensor_positive_midpoint_fluxes.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** 斜率中心是 $1/2$，因而两份未经方向尺度除法的权重都是一。分别除以 $m^2=4$，得到两个斜向表示的权重 $1/4,1/4$；在第二对角元留下 $c-1=1$ 给 $(0,1)$。加起来即
$$
 \tfrac14(2,0)(2,0)^\mathsf T
 +\tfrac14(2,2)(2,2)^\mathsf T
 +(0,1)(0,1)^\mathsf T=A .
$$
这里第一个选定方向实际上正沿水平轴，不妨保留它的给定整数长度。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** 两侧温差为 $h,-h$，故中点格式算得
$$
 \frac{a(x+h/2)-a(x-h/2)}{h}=\frac{2xh}{h}=2x.
$$
正等于 $(a u')'=2x$。若冻结在 $x$，两温差贡献恰抵消，给零；这只是在算 $a(x)u''$，不是所需的散度。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 在方向并集缺少的位置补零。若两套系数为 $g_v,h_v$，混合成 $\theta g_v+(1-\theta)h_v$，逐项非负且保留原来的平滑度。将其乘以 $vv^\mathsf T$ 后求和，得到 $\theta A+(1-\theta)A=A$。故虽然各方向权重在变，组合张量保持等于原目标。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 周期下将三点差分相邻项移位，得
$$
 \sum_i (L'_h a)_i=\sum_i a_i(\Delta_h a)_i
  =-h^{-2}\sum_i(a_{i+1}-a_i)^2<0 .
$$
严格不等式因序列不恒定，至少有一条相邻差非零。也可看到同一边上的两个端点实际用了 $a_i$ 与 $a_{i+1}$ 两份不同权重，不能交换抵消。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 改用邻点时取 $F(s)=a_v(x+sv)[u(x+sv)-u(x)]$，于是 $F''(0)=a_v D_v^2u+2(D_va_v)D_vu$。线性温差和一阶权重变化来的乘积项多出一倍。正确中点格式的这一项只有 $(D_v a_v)D_vu$；若权重恒定，两者才在这一项上没有区别。

</div>

## 第二十四章

[回到本章习题](24_implicit_variable_diffusion_comparison_and_parity_modes.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** $L$ 在 $(1,1)$ 上的特征值为零，在 $(1,-1)$ 上为 $-2w$。隐式一步的平均值保持不变，差值改为旧差值的 $1/(1+2\tau w)$ 倍。显式一步每行系数为 $1-\tau w$ 和 $\tau w$，它们都非负才对任意旧值保持最大值原理，故上界是 $\tau\le1/w$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 将 $U^{m+1}-U^m=\tau L_hU^{m+1}$ 与 $2U^{m+1}$ 作网格内积。恒等式 $2\langle x,x-y\rangle=\|x\|^2-\|y\|^2+\|x-y\|^2$ 给等式左端；右端由 $L_h$ 半负定而非正。特别地平方能量下降之量不小于一步变化的平方范数。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** $\pm2$ 的移位保持横纵两个坐标奇偶性；每个奇偶类相当于一个 $(N/2)\times(N/2)$ 的周期格，单向移位使类内连通。若 $U$ 是隐式固定向量，则 $L_hU=0$，式 (23.3) 的能量为零，正边权迫使每条边温差为零，所以 $U$ 在每个类中是常数。反之类上取常数便是平稳模式。因此维数为四，除全一外可取 $(-1)^{i_1},(-1)^{i_2},(-1)^{i_1+i_2}$，四种符号图样在奇偶类上独立。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** $A-(1/4)I$ 的最小特征值至少为 $1/4$，仍严格正定，可用定理 23.1 分解；再加入单步坐标方向各权 $1/4$，正好补回矩阵。由 (24.3)，谱隙下界至少为 $16/4=4$，所以每步在均值零空间中的收缩因子至多 $(1+4\tau)^{-1}$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 由 (24.2)，固定 $T$ 上误差至多为 $O(h^2+\tau)$。若 $\tau$ 与 $h$ 同阶，只能保证一阶；若 $\tau$ 与 $h^3$ 同阶，空间项给二阶。两种情况下比较原理都成立，误差项大小的不同并不是隐式格式突然不稳定。

</div>


## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

由定理25.2，$u_1,u_2\ge0$ 且 $u_1+u_2=2$。第一个方程为
$$
 u_1+\tau(u_1^2-u_2^2)=0.
$$
代入 $u_2=2-u_1$，$u_1^2-u_2^2=4u_1-4$，故
$$
 u_1=\frac{4\tau}{1+4\tau},\qquad
 u_2=\frac{2+4\tau}{1+4\tau}.
$$
两项均严格正，和为二。第二个方程由第一个与质量约束自动满足，唯一性由定理25.1保证。$\tau\to0$ 时恢复原初值，$\tau\to\infty$ 时两坐标均趋一。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

总量为 $1\cdot4+3\cdot0=4$，总权为四，故同质量常向量是 $(1,1)^\mathsf T$。任何固定点 $u=S_\tau u$ 都满足 $L\Phi(u)=0$，左乘 $\Phi(u)^\mathsf T$ 后由 (25.1) 得 $c_{12}(\Phi(u_1)-\Phi(u_2))^2=0$。正边权与 $\Phi$ 的严格单调性给 $u_1=u_2$，再用总量限制得唯一常值一。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

逆函数为 $\beta(w)=\operatorname{sgn}(w)|w|^{1/3}$，其原函数从零起积为 $\frac34|w|^{4/3}$。所以
$$
 J(w)=\sum_i\mu_i\left(\tfrac34|w_i|^{4/3}-f_iw_i\right)
            +\tfrac\tau2w^\mathsf TLw .
$$
第一项的正幂指数 $4/3>1$ 保证严格凸且超线性增长，减线性项不破坏强制性；二次边能量半正定。虽然在零点不能假设有光滑有界的二阶导数，$J$ 仍连续可微严格凸，并有唯一极小点。其一阶条件即 (25.3)，由逆映射得到唯一原变量解。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

设 $\mu_i=1$，只取 $c_{12}=c_{21}=1$，其它全部边权零，初值 $f=(1,0,0)^\mathsf T$。第三节点的方程独立为 $u_3=f_3=0$，所以每一步都保持零；连通分量 $\{1,2\}$ 都是正值（其总量正）。全图正总量并不意味着每个独立分量都有正总量；比较原理只保证非负，而严格正性结论需要正权图连通或者逐连通分量有正总量。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

由 $\mathbf1^\mathsf TL=0$，(25.2) 给 $\sum_i\mu_i u_i=\sum_i\mu_i f_i$，故加权均值保持。取凸函数 $\eta(s)=\frac12(s-\bar f)^2$，导数 $s-\bar f$ 单调；(25.7) 给相应平方熵不增，并且下降量至少为 $\tau\sum_{i<j}c_{ij}(u_i-u_j)(\Phi(u_i)-\Phi(u_j))$。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

$m=3$ 有 $\rho=2,\kappa_m=3/4$，不等式为 $(a-b)(a^3-b^3)\ge(3/4)(a^2-b^2)^2$。左减右为
$$
 (a-b)^2\left(a^2+ab+b^2-\tfrac34(a+b)^2\right)
   =\tfrac14(a-b)^4\ge0.
$$
直接证得所需不等式，且对于 $a\to b>0$，其原来两侧的比值趋一，吻合锐常数结论。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

零均值条件为 $\mu_1z_1+\mu_2 z_2=0$。将 $z_2=-\mu_1z_1/\mu_2$ 代入 Rayleigh 商，得到
$$
 \frac{c(z_1-z_2)^2}{\mu_1 z_1^2+\mu_2 z_2^2}
 =c\frac{(\mu_1+\mu_2)^2/\mu_2^2}{\mu_1(\mu_1+\mu_2)/\mu_2}
 =c(1/\mu_1+1/\mu_2).
$$
零均值非零空间只有一维，因此上述商就是准确谱隙。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

$\lambda_*=2$，$\bar f=1$，$\kappa_2=8/9$，所以 (26.8) 给 $\gamma=2(8/9)\cdot2=32/9$。直接把 $u=(1+h,1-h)$ 代入方程，有 $\dot h=-[(1+h)^2-(1-h)^2]=-4h$，故 $h(t)=h(0)e^{-4t}$。方差 $\mathcal V=h^2$，真实方差按 $e^{-8t}$ 下降。普适界 $32/9<8$ 不是这个简单图上的最佳指数；它在更一般的非线性和图结构下仍统一可用。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

由 (26.9)，只要 $\sum_j\log(1+\gamma\tau_j)=\infty$ 就能得到方差趋零。若无穷多 $\tau_j\ge1$，相应项至少 $\log(1+\gamma)>0$；否则余下步长均小于一，用凹性 $\log(1+\gamma s)\ge s\log(1+\gamma)$，由 $\sum_j\tau_j=\infty$ 得对数和发散。若取 $\tau_j=2^{-j-1}$，步长和有限且 $\sum_j\log(1+\gamma\tau_j)\le\gamma\sum_j\tau_j<\infty$，于是 (26.9) 右侧的乘积趋一个严格正的常数。此估计自身便不能推出当初始偏差非零时方差趋零。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

平方差恒等式给每个步长下
$$
 \mathcal V(u^{n+1})+\tfrac12\|u^{n+1}-u^n\|_M^2
       +\tau_n (u^{n+1})^\mathsf TL((u^{n+1})^m)
       =\mathcal V(u^n).
$$
最后的耗散项由 (26.4) 非负。在 $n=0,\ldots,K-1$ 上相加，方差望远镜相消，保留 $\frac12\sum_{n<K}\|u^{n+1}-u^n\|_M^2\le\mathcal V(u^0)$。令 $K\to\infty$ 得所述不等式。证明每步只要求 $\tau_n>0$，无固定步长要求。

</div>


## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

$\lambda=c/(pq)=4$，故 $a(t)=1/2+(1/4)e^{-4t}$。由 (27.6) 最优统一熵常数为 $8$，所以
$$
 H(a(t))\le e^{-8t}\left(\frac34\log\frac32+\frac14\log\frac12\right).
$$
锐的是指数八对所有初态的统一保证，不是说该固定初态在所有时间都恰取等。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$J(a)=-p\log(a/p)-q\log((1-a)/q)$。由 $\log r\le r-1$，
$$
 J(a)\ge-p(a/p-1)-q((1-a)/q-1)=0.
$$
严格凹对数的此不等式只在 $r=1$ 时取等，因此 $J(a)=0$ 当且仅当 $a=p$。由 (27.3) 得 $D=\lambda(H+J)\ge\lambda H$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

$\lambda=1/(pq)=16/3$，于是 $2\lambda=32/3$，线性系数为
$$
 \frac{\lambda(2p-1)}{3pq}
 =\frac{(16/3)(-1/2)}{3(3/16)}
 =-\frac{128}{27}.
$$
当 $a=1/4+\delta$ 且 $\delta>0$ 充分小时，负的线性项支配 $O(\delta^2)$，故耗散比值严格小于 $32/3$。这直接显示局部上限并非不对称情况下的全局锐常数。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

由 (27.1)，$\delta(t)=a(t)-p=(a(0)-p)e^{-\lambda t}$。代进 (27.7)，得
$$
 H(a(t))=\frac{(a(0)-p)^2}{2pq}e^{-2\lambda t}
                              +O(e^{-3\lambda t}).
$$
因初始偏差非零，领先系数严格正。这表明固定初态的长时间衰减指数是两倍谱隙，而 (27.8) 给的是对任何初态、从任意初始时刻起成立的统一指数，后一要求更强，因而其最大常数可以更小。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

第十四章隐式熵不等式给 $H^{j+1}+hD(a^{j+1})\le H^j$。使用 $D\ge\alpha_*H$（在平衡点两边都为零，其它内部点由定义成立），可得 $(1+h\alpha_*)H^{j+1}\le H^j$。给定对称参数时 $\alpha_*=8$，$h=1/8$，单步因子为 $(1+1)^{-1}=1/2$。这是从熵耗散证书得到的保守隐式界，不必是这个离散格式中所有初值的最优比值。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

设 $M=\sum_i\pi_i f_i$，则 $\sum_i\pi_i(tf_i)\log(tf_i)=t\sum_i\pi_i f_i\log f_i+tM\log t$；减去 $(tM)\log(tM)=tM\log M+tM\log t$，得 $\operatorname{Ent}(tf)=t\operatorname{Ent}(f)$。耗散每条边中的第一差乘 $t$，而对数差 $\log(tf_i)-\log(tf_j)$ 不变，故 $\mathcal D(tf)=t\mathcal D(f)$。固定其它坐标得到的函数切片一般平均值不是一；齐次性允许先归一再乘回平均值，使同一常数适用。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

由于 $f_{ij}=u_iv_j$ 归一，$\log f_{ij}=\log u_i+\log v_j$，故乘积熵恰为 $\operatorname{Ent}_\pi(u)+\operatorname{Ent}_\omega(v)$。固定 $j$，$f_{\cdot j}=v_j u$，其条件熵为 $v_j\operatorname{Ent}_\pi(u)$，按 $\omega$ 平均得第一项；固定 $i$ 的条件熵平均相同地给第二项。因此 (28.5) 的右侧等于左侧。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

第一因子锐常数 $\alpha_1=8\cdot1=8$，第二因子未调速时 $\alpha_2=8\cdot(3/2)=12$。乘生成元速率 $1/3$ 后第二因子变为四。由 (28.8)，乘积锐常数为 $\min(8,4)=4$。最慢因子决定统一常数，不需要再除以两个坐标数。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

两个边缘概率均为 $(1/2,1/2)$，所以各自边缘相对熵为零。联合平衡的四个点各概率 $1/4$；两个有质量的点各贡献 $(1/2)\log[(1/2)/(1/4)]=(1/2)\log2$，余两项取零，故联合相对熵为 $\log2>0$。相关结构产生了额外熵，边缘已经平衡并不意味着整个联合分布平衡。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

取 $f(x)=h(x_k)$ 且 $\sum_i\pi_i^{(k)}h_i=1$，则全乘积平均为一且 $\sum_x\Pi(x)f(x)\log f(x)=\sum_i\pi_i^{(k)}h_i\log h_i$（其它坐标概率和为一），故全熵等于该单因子熵。所有非 $k$ 坐标的边上 $f$ 不变，耗散为零；第 $k$ 坐标的耗散乘其它概率权后求和，恰为单因子耗散。因此只对这些函数取耗散熵比，所得下确界为 $\alpha_k$，而乘积的全部函数集合包含它们，故 $\alpha_\Pi\le\alpha_k$。对所有 $k$ 取最小，与正向张量化下界合用即得等号。

</div>


## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

$f^2=(0,1)$ 的平均值为 $1/2$，故平方熵为 $0-(1/2)\log(1/2)=(\log2)/2$。右侧 $(0-1)^2/2=1/2$。因 $\log2<1$，不等式严格。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

因为 $|f|^2=f^2$，按定义平方熵不变。逐边由 $||a|-|b||\le |a-b|$，得 $\mathcal E_\pi(|f|)\le \mathcal E_\pi(f)$。如果 $|f|$ 非恒定，连接性保证其能量正，所以同一分子除以不更大的分母不会减小比值。如果 $|f|$ 是常值，则平方熵为零，原函数即使因变号有正能量，其比值也为零，不会提高锐常数的上确界。对非负函数的上确界已包含靠近正的常值非恒定扰动所给的正比值，故限制不损失最优常数。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

平衡权为 $1/2$，故 $r=2c=3$，谱隙 $2r=6$，由定理29.1得 $C_{\rm LS}=1/r=1/3$。边系数乘二后翻转率为六、谱隙为十二、常数为 $1/6$：前两者乘二，后者除二。原因是二次能量随边系数乘二，而函数平方熵不受其改变。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

三个因子常数分别为 $1,1/4,1/9$，故 (29.6) 给乘积锐常数一。取仅依赖最慢的第一坐标的非负函数 $f_\varepsilon(x)=\sqrt{1+\varepsilon x_1}$，$0<|\varepsilon|<1$。其平方熵为 $H(\varepsilon)=\varepsilon^2/2+O(\varepsilon^4)$，第一坐标边系数 $c=r_1/2=1/2$，能量为
$$
 \frac12(\sqrt{1+\varepsilon}-\sqrt{1-\varepsilon})^2
 =\varepsilon^2/2+O(\varepsilon^4).
$$
两者比值趋一，说明该常数可由这一族函数逼近。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

令 $p=2^{-m}$。$f^2=f$ 且条目只取零、一，平方熵为 $-p\log p=p\,m\log2$。每条与 $x_0$ 邻接的边的乘积导通系数为 $p r$（由 $L$ 翻转率与平衡质量的关系），该顶点恰有 $m$ 条无向邻边，且边平方差一，其余为零。因此能量 $m p r$，比值为 $\log2/r<1/r$，严格小于锐常数，与定理29.1的两点边界例相容。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

$q=2$ 时左侧 $(4-1)^2=9$，右侧 $4(1)/4\cdot(4-1)^2=9$，取等。$q=4$ 时左侧 $(4^3-1^3)(4-1)=63\cdot3=189$，右侧 $\frac{12}{16}(4^2-1^2)^2=\frac34\cdot225=675/4=168.75$，故严格不等式成立。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

由定理30.4的充分必要关系，$q-1\le(p-1)e^{4rt}$，代入 $q=4,p=2,r=1$ 得 $3\le e^{4t}$，所以最小时间为 $(\log3)/4$。更早时要求对全部函数成立会违反必要关系。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

由 $P_tf=1+\varepsilon e^{-2t}x_1$，利用 $x_1^2=x_1^4=1$ 且奇次均值为零，
$$
 \|P_tf\|_4^4
 =1+6\varepsilon^2 e^{-4t}+\varepsilon^4e^{-8t}.
$$
同时 $\|f\|_2^4=(1+\varepsilon^2)^2=1+2\varepsilon^2+\varepsilon^4$。若 $t<(\log3)/4$，二阶系数 $6e^{-4t}>2$，故对充分小非零 $\varepsilon$，左侧严格大于右侧（四阶项不能抵消二阶正差），统一范数估计失败。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

由 Walsh 正交基与生成元的谱公式，
$$
 \mathcal E(f)=-\langle f,Lf\rangle_\Pi
 =2r\sum_S|S|\,|\widehat f(S)|^2 .
$$
给定函数的三个非零 Walsh 系数分别为 $1,1,2$，基的次数为零、一、二。故
$$
 P_t f=1+e^{-2rt}x_1+2e^{-4rt}x_1x_2,\qquad
 \|P_tf\|_2^2=1+e^{-4rt}+4e^{-8rt}.
$$
由 Parseval 直接得范数平方，无需重新枚举全部立方体点。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

均匀独立的 $x_1,x_2$ 给 $f$ 取 $2,-2$ 各概率 $1/4$，取零概率 $1/2$。于是 $\mathbb E f^2=2,\mathbb E f^4=8$，$\|f\|_4/\|f\|_2=8^{1/4}/\sqrt2=2^{1/4}$。由 (30.7) 的上界为 $\sqrt3$，而 $2^{1/4}<\sqrt3$（四次方比较 $2<9$），所以这个特定函数不达到上界。这不妨碍超收缩指数关系对全部函数是锐的。

</div>


## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

$D_1f=2x_1-x_1x_2$，因为两项都包含第一坐标；$D_2f=-x_1x_2$，第二坐标只出现在乘积项。Walsh 正交性给 $\operatorname{Var}(f)=4+1=5$、$\|D_1f\|_2^2=5$、$\|D_2f\|_2^2=1$，所以差分平方和为六。方差不等式严格，缺额一恰是二阶系数平方。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

翻转任意一个坐标都会改变该乘积的符号，故每个 $I_i=1$、总影响 $I=m$。它唯一非零 Walsh 系数为全集对应系数一，由 (31.8)，$\operatorname{NS}_\rho=(1-\rho^m)/2$。与单坐标函数相比，该噪声敏感性随维数增大而增加（固定 $0<\rho<1$）。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

该函数可写为
$$
 f=2\frac{(1+x_1)(1+x_2)}4-1
   =-\tfrac12+\tfrac12 x_1+\tfrac12 x_2+\tfrac12 x_1x_2 .
$$
故均值为 $-1/2$，方差为三项非空系数平方和 $3/4$。每个坐标只有在另一个坐标为一时才会改变函数值，因此各影响量均为 $1/2$；也可由 (31.2) 对两个含相应坐标的系数平方相加求得。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

非空系数平方均 $1/4$，两项一次、一项二次。由 (31.8)，
$$
 \operatorname{NS}_\rho
 =\tfrac18[2(1-\rho)+(1-\rho^2)]
 =\frac{(1-\rho)(3+\rho)}8 .
$$
除以 $1-\rho$，令 $\rho\uparrow1$，极限为 $1/2$。上一题总影响 $I=1$，与 $I/2$ 一致。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

$D_1f=x_1(1+x_2)$，故 $g_1=1+x_2$；$D_2f=x_2x_1$，故 $g_2=x_1$。对应剩余坐标噪声后，$T_{\sqrt s}^{(-1)}g_1=1+\sqrt s\,x_2$、$T_{\sqrt s}^{(-2)}g_2=\sqrt s\,x_1$。积分分别为 $\int_0^1(1+s)ds=3/2$ 与 $\int_0^1s\,ds=1/2$，加总为二，而 $f$ 的两个非空 Walsh 系数都为一，所以方差恰为二。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

$D_1f=x_1$，其一范数、二范数均为一，其他坐标差分均零。因此 (32.5) 右侧为 $2/(1+\log1)=2$，实际方差为一。此时普通 (31.4) 恰取等，证明 Talagrand 型常数二并不保证对每个单独函数都给更紧或最优界；其优势在一范数远小于二范数时。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

方差 $v=3/4$，最大影响 $M\le1/16$，故 $\log(1/M)\ge\log16$。由 (32.7)，
$$
 I(f)\ge \frac{3}{16}(1+\log16).
$$
这是约为 $0.707$ 的下界。普通方差界在本例给 $I(f)\ge3/4$，实际上略更强；两种证书都成立，不能因某一定参数下没有改进就否定对数项对更小最大影响时的增益。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

平衡的 $\pm1$ 值函数均值零、方差一。由 (32.8)，某个坐标 $I_i\ge(\log100)/800$，约为 $0.00576$。本例中由普通方差和 $I\le mM$ 还可得到 $M\ge1/100$，较此显式常数更强；(32.8) 的价值在于维数趋于无穷时的额外对数阶，所用常数不是最优常数。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

$s=1/4$，取负概率 $(3/4)^3=27/64$，故方差为
$$
 4(27/64)(37/64)=999/1024.
$$
由 (32.11)，每个坐标影响为 $(1/2)(3/4)^2=9/32$；共有六个坐标，故总影响为 $6\cdot9/32=27/16$。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

令 $s=2^{-w}$，则 $b_ws\to c$ 且 $b_ws^2\to0$，因此 $(1-s)^{b_w}\to e^{-c}$。取负概率趋于 $e^{-c}$，方差趋于 $4e^{-c}(1-e^{-c})$。由 (32.11)，每个影响除以 $2^{-w}=s$ 为 $2(1-s)^{b_w-1}\to2e^{-c}$。方差极限为一恰在 $e^{-c}=1/2$，故唯一 $c=\log2$。

</div>


## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

三个坐标的影响都是一，其余为零，故 $K=3$。当 $J=\{1,2\}$ 时，第三坐标均匀独立，所以 $P_Jf=x_1x_2\mathbb E X_3=0$；由引理33.2，任何只依赖前两个坐标的 Boolean 近似的错误率都是 $1/2$。当 $J$ 包含前三坐标时，$P_Jf=f$，错误率为零。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

该函数 $I_1=1$，其余影响为零，所以 $K=1$。式 (33.6) 给 $d=8$、$\tau=(1/(4\cdot2^8))^3=2^{-30}$。满足阈值的坐标只有第一个，即 $J_\tau=\{1\}$，条件平均就是原函数，符号近似准确。尽管通用大小界可能很大，实际集合恰只有一个坐标。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

由 (33.4)，低次数遗漏质量至多

$$
 2^{4-1}(2^{-24})^{1/3}\cdot2
 =2^4\cdot 2^{-8}=1/16.
$$

高次数遗漏质量至多 $K/(d+1)=2/5$，故 (33.8) 给错误率至多 $(1/16+2/5)/2=37/160$。该上界未用实际低次数谱和具体影响分布，可能较粗。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

两个保留坐标状态各有概率 $1/2$。第一状态的最优错误率 $(1-1/2)/2=1/4$，第二状态为 $(1-1/4)/2=3/8$，故平均为 $5/16$。平方误差为 $1-\mathbb Eh^2=1-(1/4+1/16)/2=27/32$，所以 (33.5) 的上界为 $27/64$，确大于准确错误率。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

由 Poincaré 不等式 $\operatorname{Var}(f)\le K\le1/10$。取 $J=\varnothing$，符号取整为均值的符号常数（零值任取），引理33.2 给错误率至多 $\operatorname{Var}(f)/2\le1/20$，所以一致率至少 $95\%$。若函数平衡，因 Boolean 值域，方差恰为一，与总影响不超过 $1/10$ 矛盾。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

展开 $f^2=a^2+b^2+c^2+2abx_1+2acx_2+2bcx_1x_2=1$。按四个 Walsh 基函数逐一对比，得 $a^2+b^2+c^2=1$、$ab=ac=bc=0$。所以只有一个系数非零且为 $\pm1$，全部可能为 $1,-1,x_1,-x_1,x_2,-x_2$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

按正坐标个数 $n=0,1,2,3$ 分类，$x_1+x_2+x_3=2n-3$，乘积为 $(-1)^{3-n}$。代入所给多项式，其值依次为 $-1,-1,1,1$，恰为多数函数。三个一次系数皆为 $1/2$，三次系数为 $-1/2$，其余为零，所以 $\gamma=1/4$。与任一 $x_i$ 的相关内积为 $1/2$，故不等值概率 $(1-1/2)/2=1/4$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

$\mathbb E[f(-x_i)]=-\widehat f(\{i\})=0.98$，故错误率 $(1-0.98)/2=0.01$，即 $1\%$。这里单个准确一次系数已直接决定误差，不需要先计算全谱尾；本章定理从尾质量推出至少存在某个大系数，是反方向的结构保证。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

平衡意味着方差一，故 $\Delta=10^{-4}$。由 (34.10) 和平衡情形的单坐标选择，错误率至多 $163\cdot10^{-4}=0.0163$，即不少于 $98.37\%$ 的输入上相等。这里为通用上界，并不声称实际误差正好如此。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

取 $k=4,r=64$，由构造，与 $x_0$ 的错误率为 $2^{-5}=1/32$，总影响

$$
 I(f)=1+68/16=1+17/4=21/4,
$$

又方差一，故亏损 $\Delta=17/4$。由 (34.11) 高次数质量 $\gamma\le4/32=1/8$。这具体显示未加权谱尾可较小，次数加权亏损却可以远大于一。

</div>


## 第三十五章习题解答

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

两自由坐标产生 $m=2^2=4$ 个点，每个点在集合内有两个邻点，故 $e(A)=4\cdot2/2=4$。由 (35.1)，边界边数为 $4\cdot4-2\cdot4=8$。熵型下界为 $4(4-\log_2 4)=8$，等号成立，这也与坐标子立方体的刻画一致。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

由 $F(1)=0,F(2)=1,F(3)=F(1)+F(2)+1=2,F(4)=2F(2)+2=4$，递推得

$$
 F(6)=2F(3)+3=7,\quad
 F(7)=F(3)+F(4)+3=9,\quad
 F(12)=2F(6)+6=20.
$$

所以 $B_4(12)=4\cdot12-2\cdot20=8$。也可与补集四点的最小边界 $B_4(4)=8$ 交叉核对。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

二维坐标面有四条内部边，边界数为 $3\cdot4-2\cdot4=4$；星形中三个邻点两两相距两个坐标，故只有中心到这三个点的内部边，内部边数三，边界数 $12-6=6$。定理35.1 或 35.3 给四点的最优边界四，因此坐标面达到最优，星形没有达到。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

$0$ 到 $2^k-1$ 对应所有 $k$ 位二进制字元。当 $k\ge1$，每一位恰有一半即 $2^{k-1}$ 个数为一，对全部 $k$ 位相加得 $F(2^k)=k2^{k-1}$。$k=0$ 时只有整数零，故 $F(1)=0$。代入 (35.10)，$B_n(2^k)=n2^k-k2^k=2^k(n-k)$，与 (35.4) 下界完全相等。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

$\mu=8/32=1/4$，由 (35.6)，$\sum_iJ_i(A)\ge2\mu\log_2(1/\mu)=1$。若取等，由定理35.1，$A$ 有三自由坐标，固定两个坐标。每个固定坐标沿该坐标翻转会使 $A$ 中的八点和相应的八个补集点改变指标，所以 $J_i=16/32=1/2$；每个自由坐标的翻转不改变指标，故 $J_i=0$。两个固定坐标贡献之和为一。

</div>

## 第三十六章习题解答

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

$t=3/8$ 时前三项是 $3/8$、$(1/2)(1/4)=1/8$、$(1/4)(1/2)=1/8$，后续项全零，所以 $T(3/8)=5/8$，$B_3(3)=8(5/8)=5$。前 $3$ 个整数的数位和是 $0,1,1$，故 $F(3)=2$，从而边界数 $3\cdot3-2\cdot2=5$，吻合。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

由定理36.5 的取等构造，$m_5=(32+1)/3=11$，可取 $t_5=11/32$。因为维数五为奇数，$M_5=2/3-2^{-5}/3=21/32$。相应整数边界数 $B_5(11)=32(21/32)=21$。这说的是在所有点数下，最小边界数的最大值为二十一；它并非五维立方体中任意集合的边界上界。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

所给等式不成立。$s=1/6$ 位于引理36.3 的取等区间外，首个配对严格小于 $1/2$，故不可能总和取到 $2/3$。由 (36.5) 的首项拆分，

$$
 T(1/6)=\phi(1/6)+\tfrac12 T(1/3)
        =\tfrac16+\tfrac12\cdot\tfrac23=\tfrac12 .
$$

虽然从第二个尺度开始会出现 $1/3,2/3$ 的交替，不能把整个初始项也按 $1/3$ 计算；首项是 $1/6$，所以真实值为一半。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

由 (36.7)，$\sup_t|T(t)-L_6(t)|\le2^{-6}=1/64$。要使保证界不超过 $10^{-3}$，需 $2^{-n}\le10^{-3}$，即 $2^n\ge1000$。由于 $2^9=512<1000$、$2^{10}=1024\ge1000$，按照此上界最小充分整数为 $n=10$。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

$t=1/2$ 时 $T(t)=1/2$，仅第零项非零。对于 $h=2^{-J}$，第零项从 $1/2$ 变为 $1/2-h$，变化 $-h$。从 $k=1$ 至 $J-1$ 的每个三角波缩放项都增加 $h$（因为 $2^k t$ 为整数，$2^kh\le1/2$），后续项均为零。所以

$$
 T(1/2+h)-T(1/2)=(-h)+(J-1)h=(J-2)h.
$$

由关于 $1/2$ 的对称性，左侧增量 $T(1/2-h)-T(1/2)$ 与右侧相同。右、左两方向差商分别为 $J-2$ 与 $-(J-2)$，沿这些步长分别趋向 $+\infty$、$-\infty$。

</div>
