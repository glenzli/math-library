# 第四十二章　净位移速度偏离长期均值时，概率的指数代价怎样由正周期谱读出

上一章证明了连续周期扩散的指数位移增长率对所有实参数存在、凸且解析。这里将这一信息变为长时间平均速度的完整大偏差律，并直接从指数倾斜证明其上下界。由于增长率具有反向参数对称，其 Legendre 变换也给出正负速度的代价差。这个结论描述的是长时间指数级别，不意味着任意有限时间的连续位移概率密度已经满足逐点的方向比值。

## 42.1　增长率的斜率能覆盖整条实轴

沿用上一章模型。对 $t>0$，记速度
$$
 V_t=\frac{X_t-X_0}{t},\qquad
 \Lambda_t(k)=t^{-1}\log\mathbb E e^{tkV_t}.
$$
由 (41.4)，$\Lambda_t(k)\to\lambda(k)$ 对每个实 $k$；$\lambda(0)=0$。定义速度率函数
$$
 I(v)=\sup_{k\in\mathbb R}\{kv-\lambda(k)\}.
 \tag{42.1}
$$

**引理 42.1（最优倾斜参数及率函数的基本性质）。** $\lambda$ 严格凸、实解析，$\lambda'$ 连续严格增且值域为 $\mathbb R$。对每个 $v\in\mathbb R$，存在唯一实参数 $k(v)$ 使 $\lambda'(k(v))=v$。因此
$$
 I(v)=k(v)v-\lambda(k(v)).
 \tag{42.2}
$$
$I$ 非负、连续，且其有限水平集是紧集。

**证明。** 凸性及实解析性由上一章。若一个凸函数不严格凸，则存在非退化区间上仿射；由实解析性唯一延拓，$\lambda$ 将在整个实轴仿射，与 (41.6) 的二次增长矛盾。对可微严格凸函数，导数单调，若两点导数相同，凸性强迫其间导数常量而区间仿射，矛盾，故这里导数严格增。再由 (41.6)，$\lambda(k)/|k|\to+\infty$（$|k|\to\infty$），若右端导数有有限上界则函数至多线性增长，左端类似；因此导数值域为 $\mathbb R$。导数的逆函数 $k(v)$ 连续，由严格凸性，$kv-\lambda(k)$ 在唯一驻点达到全局最大，得 (42.2)。

取 $k=0$ 得 $I(v)\ge0$，连续性由 (42.2) 及 $k(v)$ 的连续性得到。固定任意 $K>0$，由取 $k=K\operatorname{sgn}v$ 可得 $I(v)\ge K|v|-\max(\lambda(K),\lambda(-K))$，所以当 $|v|\to\infty$ 率函数无界增长，闭的有限水平集有界，故紧。证毕。

速度 $v_*=\lambda'(0)$ 为唯一使 $I(v)$ 等于零的点：这个点由 $k=0$ 达到零；若 $v\ne v_*$，$k=0$ 不是该严格凹极大问题的驻点，最大值必严格正。也可通过下文证明中的指数矩倾斜集中，直接推出原过程的速度指数集中到 $v_*$。

## 42.2　直接用指数倾斜证明局部概率下界

对每个 $k$ 及有限时刻 $t$，定义只到该时刻为止的指数倾斜概率
$$
 \frac{d\mathbb P_t^k}{d\mathbb P}
       =\frac{e^{tkV_t}}{\mathbb E e^{tkV_t}} .
 \tag{42.3}
$$
这里不是 (41.3) 的全过程鞅变换，而是终端时刻的概率倾斜；它们的归一化不同。其适合求 $V_t$ 在指数尺度上的集中点：对于任意实 $h$，
$$
 t^{-1}\log\mathbb E_t^k e^{thV_t}
       =\Lambda_t(k+h)-\Lambda_t(k)
       \longrightarrow\lambda(k+h)-\lambda(k).
 \tag{42.4}
$$

**引理 42.2（倾斜法下的指数集中）。** 固定 $k$、$v=\lambda'(k)$，对任意 $\delta>0$，存在 $c_\delta>0$ 使充分大的 $t$ 有
$$
 \mathbb P_t^k(|V_t-v|\ge\delta)\le 2e^{-c_\delta t}.
 \tag{42.5}
$$

**证明。** 对右尾，取 $h>0$，Markov 不等式给
$$
 \limsup_{t\to\infty}\frac1t\log\mathbb P_t^k(V_t\ge v+\delta)
       \le-h(v+\delta)+\lambda(k+h)-\lambda(k).
$$
因 $\lambda$ 在 $k$ 可微，对充分小固定正 $h$，$\lambda(k+h)-\lambda(k)\le h(v+\delta/2)$，故右边至多 $-h\delta/2<0$。左尾用 $h<0$ 同理：其上界为 $-h(v-\delta)+\lambda(k+h)-\lambda(k)$，利用左侧的可微性取足够小固定负 $h$，同样严格为负。取两个负界的较小绝对量再稍缩小，得 (42.5)。证毕。

为了恢复原概率，对 $|V_t-v|<\delta$ 的事件 $E$ 作换测度：
$$
 \mathbb P(E)=
   \mathbb E_t^k[\mathbf1_E e^{-tkV_t}]\, e^{t\Lambda_t(k)}
   \ge \mathbb P_t^k(E)\,
      \exp(t\Lambda_t(k)-tkv-t|k|\delta).
$$
若 $k=k(v)$，则由 (42.5) 的集中性，$\mathbb P_t^k(E)\to1$，故
$$
 \liminf_{t\to\infty}t^{-1}\log\mathbb P(|V_t-v|<\delta)
          \ge -I(v)-|k(v)|\delta.
 \tag{42.6}
$$
通过让事件区间继续缩小可取得精确的局部下界。

## 42.3　用指数上界覆盖全部闭集

对任意 $v$ 与 $\delta>0$，取 $k(v)$。在 $|V_t-v|<\delta$ 内有 $k(v)V_t\ge k(v)v-|k(v)|\delta$，所以
$$
 \limsup_{t\to\infty}t^{-1}\log\mathbb P(|V_t-v|<\delta)
          \le -I(v)+|k(v)|\delta .
 \tag{42.7}
$$
等式方向来自 Markov 不等式，无论 $k(v)$ 正或负均成立。还需控制无穷远尾部。任取 $K>0$，
$$
 \limsup_{t\to\infty}t^{-1}\log\mathbb P(|V_t|\ge R)
       \le -KR+\max(\lambda(K),\lambda(-K)).
 \tag{42.8}
$$
因为右尾、左尾各自有相应指数界，而两概率和的单位时间对数上界不超过两者较大的指数界。固定 $K>0$ 再令 $R\to\infty$，得到任意强的指数紧性。

**定理 42.3（速度的大偏差原理）。** 对任意开集 $G\subset\mathbb R$、闭集 $F\subset\mathbb R$，
$$
 \begin{aligned}
 \liminf_{t\to\infty}t^{-1}\log\mathbb P(V_t\in G)
      &\ge-\inf_{v\in G}I(v),\\
 \limsup_{t\to\infty}t^{-1}\log\mathbb P(V_t\in F)
      &\le-\inf_{v\in F}I(v).
 \end{aligned}
 \tag{42.9}
$$

**证明。** 对非空开集任一 $v\in G$ 选充分小邻域包含于 $G$，用 (42.6) 后令 $\delta\downarrow0$，再对 $v\in G$ 取上确界得到下界。空集情形按 $\inf\varnothing=+\infty$ 约定。

若闭集非空，记 $m=\inf_F I$（由 $I$ 有限非负，$m$ 有限）。先取某个大 $R$ 使 (42.8) 的右端小于 $-m-1$。$F\cap[-R,R]$ 紧；若非空，对其中每个 $v$ 取小邻域半径 $\delta_v$，使 $|k(v)|\delta_v<\epsilon$。由 (42.7) 每一邻域的概率指数上界至多 $-I(v)+\epsilon\le-m+\epsilon$，有限覆盖保证紧部分也满足同一上界。空紧部分可省略。再加无穷远尾概率，整体上界仍为 $-m+\epsilon$，令 $\epsilon\downarrow0$ 得结论。证毕。

这是一维、全实参数的速度大偏差原理。这里不只是形式上将矩母函数作 Legendre 变换，而是利用解析增长率的可微性、导数完整值域及指数尾控制逐步证明了开闭集界。若对其他模型仅知增长率在有限参数区间存在，或者增长率不可微，不能原样使用这个证明。

## 42.4　完成绕行和真实位移拥有同一速度率函数

第四十章的完成绕行数记为 $W_t$，真实位移与 $LW_t$ 的差有确定上界 $L$，即 $|X_t-X_0-LW_t|\le L$。因此速度差至多 $L/t$。两个随机速度在大偏差尺度上等价：对闭集 $F$，当 $L/t\le\epsilon$，若完成绕行速度在 $F$，真实速度在闭膨胀 $F^\epsilon=\{v:\operatorname{dist}(v,F)\le\epsilon\}$，反方向也一样；对开集内的小区间，另一速度在充分小的内缩区间就保证本速度仍在开集。用 (42.9) 的上下界并令 $\epsilon\downarrow0$，可得到 $LW_t/t$ 的同一 (42.9)。闭集上 $\inf_{F^\epsilon}I\to\inf_F I$ 是因为 $I$ 的水平集紧，若限值较小将能选一列有界近极值点趋于 $F$ 中反例。于是完成绕行的精确有限时刻对称性与真实位移的长时指数对称性在此得到统一，但两个随机量的有限时刻概率法依然不同。

## 42.5　率函数的方向对称及常漂移的例子

**推论 42.4（反向速度的指数代价差）。** 设周期亲和积分为 $\mathcal A$，则所有实速度满足
$$
 I(v)-I(-v)=-\frac{\mathcal A}{L}v .
 \tag{42.10}
$$

**证明。** 由 (41.8)，在 Legendre 上确界中作变量替换 $k=-\mathcal A/L-h$：
$$
 I(-v)=\sup_k[-kv-\lambda(k)]
      =\mathcal A v/L+\sup_h[hv-\lambda(h)]
      =\mathcal A v/L+I(v).
$$
移项即得。证毕。

正漂移偏置 $\mathcal A>0$ 时，同一正速度 $v>0$ 的指数代价比负速度低 $\mathcal A v/L$。这属于 $t\to\infty$ 的率函数关系，可以在先取长时间、再缩小速度区间的意义下描述正负速度概率指数的差。它不声称每个连续位移值在任意有限时间的密度比正好服从固定指数律。

作为可完全核对的简单例子，若 $b(x)\equiv B_0$，则
$$
 \lambda(k)=B_0 k+Dk^2,\qquad I(v)=\frac{(v-B_0)^2}{4D}.
 \tag{42.11}
$$
后式来自求 $kv-B_0k-Dk^2$ 的最大值（$k=(v-B_0)/(2D)$），也与 $V_t$ 的 Gaussian 分布 $N(B_0,2D/t)$ 一致。这时 $\mathcal A=B_0 L/D$，所以
$I(v)-I(-v)=-B_0v/D=-\mathcal A v/L$。非恒定周期漂移的率函数一般不必是二次函数，即便仍满足同一方向对称关系。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 由 (41.6) 给出率函数 $I(v)$ 与二次函数的上下界，要求仅依赖 $D$ 与 $B=\|b\|_\infty$。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 若 $\mathcal A=0$，证明 $I$ 是偶函数，且唯一零点是 $0$。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 对常漂移 $B_0=2,D=1$，计算速度 $v=3$ 及 $v=-3$ 的率函数值，并核对 (42.10)。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 用 (42.2) 和 $\lambda(0)=0$ 说明原速度 $V_t$ 在概率意义下收敛至 $\lambda'(0)$，无需单独使用更新大数律。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 证明 $\lambda'(k)$ 与 $\lambda'(-\mathcal A/L-k)$ 互为相反数，求速度零所对应的唯一倾斜参数，并将 $I(0)$ 写成 $\lambda$ 在该参数下的值。

</div>
