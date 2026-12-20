# 第四章　从 Lagrange 方程到 Hamilton 方程

一辆质量为 $m>0$ 的小车在光滑的水平直轨上运动，沿轨道只受一个理想弹簧的力。以平衡位置为原点，用 $x$ 记录有符号的位移。弹簧的劲度为 $k>0$，合力为 $-kx$，所以一维恒质量运动方程是 $m\ddot x=-kx$。若同时记下普通动量 $P=m\dot x$，便有 $\dot x=P/m$ 和 $\dot P=-kx$。这两个变化率都可以从机械能 $E(x,P)=P^2/(2m)+kx^2/2$ 读出：对 $P$ 求偏导得到 $\dot x$，对 $x$ 求偏导再取负得到 $\dot P$。

现在换一把尺子，用 $q=x/2$ 标记同一个位置。若照原样取 $s=m\dot q$，动能就写成 $2s^2/m$。机械能对 $s$ 的偏导是 $4s/m$，而我们要的变化率却是 $\dot q=s/m$。两者只在速度为零时相等。小车并没有因为换了刻度而改变运动。要修正的不是弹簧的规律，而是与新坐标配对的动量。

## 用共轭动量替换速度

沿用前面“广义坐标与 Lagrange 方程”中的保守情形。坐标规则不随时间改变；若有约束，约束反力不做虚功；其余广义力由不显含时间的势能 $V$ 给出。设 $n$ 为正整数，构型 $q$ 取值于非空开集 $U\subset\mathbb R^n$，速度变量 $v$ 取值于 $\mathbb R^n$。本章的 Lagrange 函数是
$$
L(q,v)=\tfrac12 v^{\mathsf T}M(q)v-V(q),
\qquad (q,v)\in U\times\mathbb R^n.
\tag{4.1}
$$
其中矩阵函数 $M$ 光滑且逐点对称正定，$V:U\to\mathbb R$ 光滑。

向量一律写成列向量。$\partial_q L$ 是固定 $v$ 对 $q$ 求得的列梯度，$\partial_v L$ 则固定 $q$。求偏导时，$q$ 和 $v$ 是独立输入；沿运动取值时，才令 $v=\dot q(t)$。在上述力学条件下，前面给出的 Lagrange 方程要求开区间 $I$ 上的 $C^2$ 曲线 $q:I\to U$ 满足
$$
\frac{d}{dt}\partial_v L(q(t),\dot q(t))
=\partial_q L(q(t),\dot q(t)),
\qquad t\in I.
\tag{4.2}
$$

**定义 4.1（共轭动量）。** 对每个状态 $(q,v)\in U\times\mathbb R^n$，称 $p(q,v)=\partial_v L(q,v)$ 为与坐标 $q$ 共轭的动量。

对式（4.1），将 $v$ 换成 $v+\varepsilon h$ 并对 $\varepsilon$ 在零处求导。由于 $M(q)$ 对称，二次项给出的两个一次贡献相等，导数为 $h^{\mathsf T}M(q)v$。这对任意 $h\in\mathbb R^n$ 成立，因而
$$
p(q,v)=M(q)v.
$$
定义 4.1 记录的是在**同一位置**改变速度时，$L$ 怎样变化。换了坐标，同样大小的坐标速度增量可以对应不同大小的实际速度增量，所以不能把旧坐标中的动量公式原样搬过来。

**命题 4.2（速度与动量的可逆换元）。** 设 $n$ 为正整数，$U\subset\mathbb R^n$ 为非空开集，$M:U\to\mathbb R^{n\times n}$ 光滑。若对每个 $q\in U$，$M(q)$ 对称正定，即对称且对任意非零 $\xi\in\mathbb R^n$ 有 $\xi^{\mathsf T}M(q)\xi>0$，则
$$
(q,v)\longmapsto (q,M(q)v)
$$
是从 $U\times\mathbb R^n$ 到自身的光滑双射，光滑逆映射为 $(q,p)\mapsto(q,M(q)^{-1}p)$。若把正定条件换成每个 $M(q)$ 都可逆，结论仍成立。

**证明。** 固定 $q$。若 $M(q)\xi=0$，则 $\xi^{\mathsf T}M(q)\xi=0$，由正定性得 $\xi=0$。方阵的核只有零向量，所以 $M(q)$ 可逆。一旦可逆，对任意给定的 $p$，方程 $M(q)v=p$ 就有唯一解 $v=M(q)^{-1}p$。按逆矩阵的余子式公式，$M(q)^{-1}$ 的各项都是光滑函数除以处处非零的 $\det M(q)$，所以逆映射也是光滑的。若已知每个 $M(q)$ 可逆，则不需要证明中的正定性一步。

这一步换的是状态的记法，还没有解运动方程。给定初始位置后，报出初始速度和报出初始共轭动量包含同样的信息。接下来的问题是：能否直接用位置和动量写出各自的变化率？

## 从一个函数读出两条方程

写 $w(q,p)=M(q)^{-1}p$。如果只把 $v=w(q,p)$ 代回 $L$，求偏导时就会出现由 $w$ 的变化带来的一项，它的系数正是 $\partial_v L(q,w)=p$。乘积 $p^{\mathsf T}w$ 的导数里也有这一项。用乘积减去代入后的 $L$，就有机会把这两项消去。

**定义 4.3（Hamilton 函数与 Hamilton 方程）。** 对式（4.1），若每个 $M(q)$ 都可逆，则在 $U\times\mathbb R^n$ 上定义 Hamilton 函数
$$
H(q,p)=\tfrac12 p^{\mathsf T}M(q)^{-1}p+V(q).
$$
对任意 $C^1$ 函数 $H:U\times\mathbb R^n\to\mathbb R$，称下列方程为它的 Hamilton 方程：
$$
\dot q=\partial_p H(q,p),\qquad
\dot p=-\partial_q H(q,p).
\tag{4.3}
$$
这里 $\partial_p H$ 固定 $q$，$\partial_q H$ 固定 $p$。这样的 $H$ 只以 $(q,p)$ 为自变量，不显含时间，称为自主的。

**命题 4.4（两种运动方程等价）。** 设 $n$ 为正整数，$U\subset\mathbb R^n$ 为非空开集，$M:U\to\mathbb R^{n\times n}$ 和 $V:U\to\mathbb R$ 光滑。设对每个 $q\in U$，$M(q)$ 对称正定；也可只要求它对称且可逆。取 $L(q,v)=\tfrac12 v^{\mathsf T}M(q)v-V(q)$ 和 $H(q,p)=\tfrac12 p^{\mathsf T}M(q)^{-1}p+V(q)$。对任意非空开区间 $I\subset\mathbb R$，赋值
$$
q\longmapsto (q,p),\qquad p(t)=M(q(t))\dot q(t)
$$
在满足式（4.2）的 $C^2$ 曲线 $q:I\to U$ 与满足式（4.3）的 $C^1$ 曲线 $(q,p):I\to U\times\mathbb R^n$ 之间给出双射。逆映射把 $(q,p)$ 送到 $q$。

**证明。** 由命题 4.2，$w(q,p)=M(q)^{-1}p$ 光滑。把 $p=M(q)w$ 代入定义 4.3 中的 $H$，可核对
$$
H(q,p)=p^{\mathsf T}w(q,p)-L(q,w(q,p)).
\tag{4.4}
$$
事实上，右边是 $w^{\mathsf T}M(q)w$ 减去 $\tfrac12 w^{\mathsf T}M(q)w-V(q)$，与定义中的式子相同。

固定 $(q,p)$，取任意增量方向 $a,b\in\mathbb R^n$。沿 $(q+\varepsilon a,p+\varepsilon b)$ 对式（4.4）在 $\varepsilon=0$ 处求导。把 $w$ 在此方向上的导数记为 $c$，链式法则给出
$$
\begin{aligned}
(\partial_q H)^{\mathsf T}a+(\partial_p H)^{\mathsf T}b
&=b^{\mathsf T}w+p^{\mathsf T}c
  -\partial_q L(q,w)^{\mathsf T}a-\partial_v L(q,w)^{\mathsf T}c\\
&=b^{\mathsf T}w-\partial_q L(q,w)^{\mathsf T}a .
\end{aligned}
$$
最后一步用到定义 4.1 的公式 $\partial_v L(q,w)=M(q)w=p$，所以含 $c$ 的两项恰好抵消。分别令 $a=0$ 和 $b=0$，得到两个恒等式：
$$
\partial_p H(q,p)=w(q,p),\qquad
-\partial_q H(q,p)=\partial_q L(q,w(q,p)).
\tag{4.5}
$$

若 $q$ 是式（4.2）的 $C^2$ 解，令 $p=M(q)\dot q$，则 $p$ 是 $C^1$ 的，且 $w(q,p)=\dot q$。式（4.5）的第一式给出 $\dot q=\partial_p H$；式（4.2）和式（4.5）的第二式给出 $\dot p=\partial_q L(q,\dot q)=-\partial_q H$。

反过来，若 $(q,p)$ 是式（4.3）的 $C^1$ 解，则 $\dot q=w(q,p)$。右边是光滑函数与 $C^1$ 曲线的复合，因而 $\dot q$ 是 $C^1$ 的，$q$ 是 $C^2$ 的。又有 $p=M(q)\dot q=\partial_v L(q,\dot q)$，代入 $\dot p=-\partial_q H$ 并用式（4.5），便得到式（4.2）。投影后重新计算动量会得到原来的 $p$，所以两种操作互逆。

在式（4.5）的第二式里，左边固定的是 $p$；右边则要先固定 $v$ 求偏导，再代入 $v=w(q,p)$。例如，沿一条解，第 $i$ 个动量分量满足
$$
\dot p_i=\tfrac12\dot q^{\mathsf T}(\partial_{q_i}M(q))\dot q
-\partial_{q_i}V(q).
$$
若 $M$ 是常矩阵，第一项为零。若 $M$ 随位置变化，即使势能是常数，共轭动量也不一定守恒。

## 自主系统的能量与单个弹簧

$H$ 的式子里没有 $t$，并不意味着把任意曲线 $(q(t),p(t))$ 代进去都会得到常数。真正使变化率为零的是 Hamilton 方程中两条变化率的配合。

**命题 4.5（自主 Hamilton 函数守恒）。** 设 $n$ 为正整数，$U\subset\mathbb R^n$ 为非空开集，$H:U\times\mathbb R^n\to\mathbb R$ 为 $C^1$ 自主函数。若非空开区间 $I\subset\mathbb R$ 上的 $C^1$ 曲线 $(q,p):I\to U\times\mathbb R^n$ 满足式（4.3），则对任意 $t,t_0\in I$，
$$
H(q(t),p(t))=H(q(t_0),p(t_0)).
$$

**证明。** 沿曲线用链式法则，再代入式（4.3），得
$$
\begin{aligned}
\frac{d}{dt}H(q(t),p(t))
&=(\partial_q H)^{\mathsf T}\dot q+(\partial_p H)^{\mathsf T}\dot p\\
&=(\partial_q H)^{\mathsf T}\partial_p H
  -(\partial_p H)^{\mathsf T}\partial_q H=0 .
\end{aligned}
$$
两个标量内积相等，因此抵消。由一元微分中值定理，导数在区间上处处为零的函数在该区间上是常数。

对于命题 4.4 的系统，用 $p=M(q)\dot q$ 代入 $H$，得到 $\tfrac12\dot q^{\mathsf T}M(q)\dot q+V(q)$，正是动能与势能之和。因此命题 4.5 也证明了原 Lagrange 解的机械能守恒。若 $M$ 正定且能量为 $E$，沿解必有 $V(q)\le E$。当 $V(q)=E$ 时，动能为零，所以此刻速度为零；至于下一刻会不会动起来，还要看动量的变化率。

**例题 4.6（从静止释放弹簧小车）。** 在光滑水平直轨上，质量为 $m>0$ 的小车只受劲度为 $k>0$ 的单个理想弹簧的水平作用。这次直接以有符号的实际位移为 $q\in\mathbb R$。求 Hamilton 方程，以及从 $q(0)=A$、$\dot q(0)=0$ 释放时的运动和能量，其中 $A\in\mathbb R$。

**解。** 此时 $M(q)=m$，势能取 $V(q)=kq^2/2$，其负导数为弹簧力 $-kq$。由定义 4.1 和定义 4.3，
$$
p=m\dot q,\qquad H(q,p)=\frac{p^2}{2m}+\frac{kq^2}{2},\qquad
\dot q=\frac{p}{m},\quad \dot p=-kq.
$$
消去 $p$ 得 $\ddot q=-(k/m)q$。令 $\omega=\sqrt{k/m}$，取
$$
q(t)=A\cos(\omega t),\qquad p(t)=-m\omega A\sin(\omega t).
$$
它们满足初值；对 $q$ 求导得到 $p/m$，对 $p$ 求导得到 $-m\omega^2 A\cos(\omega t)=-kq$，故在整个实轴上满足两条方程。由命题 4.4，这也给出了小车的 Lagrange 运动。

命题 4.5 允许我们直接在初态算出能量 $H=kA^2/2$。同一命题还可以核对唯一性：两条方程线性齐次，任何另一组同初值的解与上式之差仍满足同一组方程，且初态为 $(0,0)$。差的能量因而恒为零，而 $m,k>0$ 保证二次型只在两个分量都为零时才为零。所以两解相同。当 $A=0$ 时，小车始终静止；当 $A\ne0$ 时，虽然释放瞬间 $\dot q(0)=0$，却有 $\dot p(0)=-kA\ne0$。

## 正定性与可逆性的分界

命题 4.2 和命题 4.4 区分了两个要求。正定性使非零速度具有严格为正的动能，也保证每个位置都能从动量恢复速度。只为换元和推导方程，则对称性和逐点可逆性已经够用。反过来，如果某个 $M(q)$ 有非零核向量 $\xi$，那么 $v$ 与 $v+\xi$ 在那个位置给出同一个动量。

**例题 4.7（不正定但可逆）。** 在 $U=\mathbb R$ 上取 $M(q)=-1$、$V(q)=0$。求两种运动方程，判断它们是否仍然等价。

**解。** $M$ 对称且可逆，但 $v^{\mathsf T}Mv=-v^2<0$ 对每个非零 $v$ 成立。由定义 4.1 和定义 4.3，$p=-v$，$H=-p^2/2$。Hamilton 方程为 $\dot q=-p$、$\dot p=0$，合起来就是 $\ddot q=0$ 和 $p=-\dot q$。另一方面，$L=-v^2/2$，式（4.2）给出 $\frac{d}{dt}(-\dot q)=0$。这与命题 4.4 的可逆情形一致，但这里的二次项不是通常的正动能。

**反例 4.8（半正定可能丢失运动信息）。** 在 $U=\mathbb R^2$ 上取 $M=\operatorname{diag}(1,0)$、$V=0$。不存在定义在 $U\times\mathbb R^2$ 上的 $C^1$ 函数，使这一系统的每条 Lagrange 解连同其共轭动量都满足该函数的 Hamilton 方程。

**证明。** 对任意速度 $v$，有 $v^{\mathsf T}Mv=v_1^2\ge0$，所以 $M$ 半正定，却不能反解速度：$p=(v_1,0)^{\mathsf T}$ 完全没有记录 $v_2$。由式（4.2），运动方程只有 $\ddot q_1=0$，第二个分量给出 $0=0$。因此 $q(t)=(t,0)^{\mathsf T}$ 和 $\widetilde q(t)=(t,t)^{\mathsf T}$ 都是定义在 $\mathbb R$ 上的解。在 $t=0$，两条曲线有相同的 $q=(0,0)^{\mathsf T}$ 和 $p=(1,0)^{\mathsf T}$，但速度分别是 $(1,0)^{\mathsf T}$ 和 $(1,1)^{\mathsf T}$。式（4.3）的第一式在同一个 $(q,p)$ 处只能给出一个 $\dot q$，不可能同时容纳这两条解。这里缺的不只是一个逆矩阵，而是决定运动所需的信息。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（换一把尺子）。** 在开头的弹簧系统中，改用 $q=x/2$。求与 $q$ 共轭的动量 $p$ 及它与 $P=m\dot x$ 的关系。写出新坐标下的 $H$ 和 Hamilton 方程，再还原为 $(x,P)$ 的两条方程。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（随位置变化的系数）。** 在 $U=\mathbb R$ 上取 $M(q)=1+q^2$、$V(q)=q^2/2$。写出 Hamilton 方程并消去 $p$ 得到关于 $q$ 的二阶方程，再直接用 Lagrange 方程核对。在 $q=1$、$\dot q=1$ 的状态，$\dot p$ 等于 $-V'(q)$ 吗？

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（正定与可逆的参数范围）。** 设 $a\in\mathbb R$，在 $U=\mathbb R^2$ 上取 $V=0$ 和
$$
M_a=\begin{pmatrix}1&a\\a&1\end{pmatrix}.
$$
分别求 $M_a$ 正定、可逆的参数范围。可逆时写出 $H$；不可逆时，写出 $p=M_av$ 可以取到的所有动量，并对每个这样的 $p$ 写出产生它的所有速度。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（守恒能否代替方程）。** 在例题 4.6 的弹簧系统中，设 $q$ 是开区间 $I$ 上的 $C^2$ 曲线，$p=m\dot q$，且 $H(q(t),p(t))$ 在 $I$ 上恒定。证明在 $\dot q(t)\ne0$ 的时刻，第二条 Hamilton 方程成立。若 $\dot q$ 的零点都是孤立的，证明该方程在整个 $I$ 上成立。去掉孤立性的条件后，给出一个反例。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（时间显含在函数中）。** 让一维的 $H(t,q,p)$ 为 $C^1$ 函数，并仍用固定 $t$ 的偏导来规定 $\dot q=\partial_p H$、$\dot p=-\partial_q H$。求沿任意 $C^1$ 解的 $\frac{d}{dt}H(t,q(t),p(t))$。再取 $H(t,q,p)=p^2/(2m)-atq$，其中 $m>0$、$a\ne0$，求初态 $q(0)=p(0)=0$ 的解，并判断沿此解 $H$ 是否守恒。

</div>
