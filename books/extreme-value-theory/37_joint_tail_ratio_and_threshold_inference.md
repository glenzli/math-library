# 第三十七章　已经一起越界以后，怎样辨认它们来自同一次冲击

两处读数一起超过阈值时，既可能是同一次公共冲击，也可能是两处各自碰上了罕见冲击。在前一情形，两读数常沿相等的方向冲出去；在后一情形，超过阈值后的高度不必接近。基于[上一章](36_hidden_regular_variation_and_shared_shocks.md)的显式模型，可以先算二者相差有多大，再判断从有限共同越界记录中估计联合尾指数需要多少样本。

## 37.1 共同越界样本的两种来源

保留 $A,B$ 独立同分布 Pareto$(\alpha)$、$Z$ 独立 Pareto$(\beta)$，$\beta>\alpha$，$X=\max(A,Z),Y=\max(B,Z)$。令
$$
 M=\min(X,Y),\qquad R=\frac{\min(X,Y)}{\max(X,Y)}\in(0,1].
$$
用于估计的门槛是 $M>t$，即两处都越界。该事件恰分解成两个互斥部分：
$$
 \{Z>t\}\quad\text{与}\quad \{Z\le t,\ A>t,\ B>t\}.
 \tag{37.1}
$$
因此 $M$ 的尾概率为
$$
 q(t)=\mathbb P(M>t)=t^{-\beta}+(1-t^{-\beta})t^{-2\alpha},\qquad t\ge1 .
 \tag{37.2}
$$
前一事件的条件权重 $w_t=t^{-\beta}/q(t)$，依 $\beta<2\alpha,\ \beta=2\alpha,\ \beta>2\alpha$ 分别趋于 $1,\ 1/2,\ 0$。这是按共同越界事件而不是按所有记录计量的权重。

**命题 37.1（比值的条件极限）。** 给定 $M>t$，比值 $R$ 的条件律趋于 $w\,\delta_1+(1-w)G_\alpha$，其中 $w=\lim w_t$，$G_\alpha$ 在 $0\le r\le1$ 上的分布函数为 $r^\alpha$。在第二种来源 $\{Z\le t,A>t,B>t\}$ 中，$R$ 与 $M/t$ 独立，后者服从 Pareto$(2\alpha)$。

**证明。** 在 $Z>t$ 时，若 $A,B$ 都不超过 $Z$，则 $X=Y=Z$、$R=1$。例外事件的条件概率至多 $2t^{-\alpha}$：由独立性与 $Z>t$，两处的额外冲击任一超过 $Z$ 的概率可由任一超过 $t$ 控制。因此第一种来源下的比值律趋于 $\delta_1$。在第二种来源下，$X=A,Y=B$，且 $(A/t,B/t)$ 服从两个独立同分布的 Pareto$(\alpha)$。这对比值的规律可用指数间隔算：令 $E_1=\log(A/t)$、$E_2=\log(B/t)$，它们是独立的速率 $\alpha$ 指数。最小值 $U$ 与差的绝对值 $V$ 的联合密度在 $u,v>0$ 为 $2\alpha^2 e^{-2\alpha u}e^{-\alpha v}$，因为从 $E_1=u,E_2=u+v$ 和交换坐标两类得到，Jacobian 均为 1。故 $U$、$V$ 独立，分别速率 $2\alpha,\alpha$，并有 $M/t=e^U$、$R=e^{-V}$，得到所需规律。按（37.1）混合两部分证明结论。

若恰需区分“方向很接近”和“读数完全相同”，在连续分布模型里还有一个直接的核对。等值且超过 $t$ 必由 $Z>t$ 且 $Z$ 同时盖过 $A,B$ 产生，故
$$
 \mathbb P(X=Y,\ M>t)
 =\int_t^\infty \beta z^{-\beta-1}(1-z^{-\alpha})^2\,dz
 =t^{-\beta}-\frac{2\beta}{\beta+\alpha}t^{-\beta-\alpha}
       +\frac{\beta}{\beta+2\alpha}t^{-\beta-2\alpha}.
 \tag{37.3}
$$
条件平局概率因此也趋 $w$；若读数经过四舍五入，独立来源也可能显示相同数值，未校正的平局次数就不能按（37.3）解释。

## 37.2 两层阈值就能估内部尾指数

设有 $n$ 个独立同分布的观测对。门槛 $t_n\to\infty$ 是事前给定的，倍率 $b>1$ 固定。记
$$
 N_n=\#\{i:M_i>t_n\},\qquad
 N_n^+=\#\{i:M_i>bt_n\}.
$$
以 $\gamma=\min(\beta,2\alpha)$ 为内部尾指数，令 $p_n=q(bt_n)/q(t_n)$ 以及 $p_*=b^{-\gamma}$。由于（37.2），$p_n\to p_*$。在两计数都为正时取
$$
 \widehat\gamma_n=-\frac{\log(N_n^+/N_n)}{\log b}.
 \tag{37.4}
$$
任一计数为零时先规定一个备用值；下面的条件会使触发备用值的概率趋零。

**定理 37.2（共同越界数量决定采样精度）。** 若 $nq(t_n)\to\infty$，则 $\widehat\gamma_n\to\gamma$ 依概率，并且以 $\gamma_n=-\log(p_n)/\log b$ 作中心，
$$
 \sqrt{nq(t_n)}\bigl(\widehat\gamma_n-\gamma_n\bigr)
 \ \Longrightarrow\
 N\!\left(0,\frac{1-p_*}{p_*(\log b)^2}\right).
 \tag{37.5}
$$
若另外满足 $\sqrt{nq(t_n)}(\gamma_n-\gamma)\to0$，可在（37.5）中用 $\gamma$ 替代 $\gamma_n$。

**证明。** 每个观测按 $M_i\le t_n$、$t_n<M_i\le b t_n$、$M_i>b t_n$ 三类计数。由三项分布（或条件于哪些记录越过第一道阈值），$N_n\sim\operatorname{Binomial}(n,q(t_n))$，给定 $N_n=k$ 时，
$N_n^+\sim\operatorname{Binomial}(k,p_n)$。因此 $N_n/(nq(t_n))\to1$ 依概率：其归一方差至多 $1/(nq(t_n))$，而归一均值恰为一。条件方差 $\operatorname{Var}(N_n^+/k\mid N_n=k)=p_n(1-p_n)/k$，由 $k$ 趋无穷依概率可知比值依概率趋 $p_*\in(0,1)$，同时证明备用情形概率趋零。

给定 $N_n=k$，中心化的 $\sqrt{k}(N_n^+/k-p_n)$ 是 $k$ 个有界 Bernoulli 的中心化和；标准化一项的特征函数取乘积，对固定自变量可展开为 $e^{-z^2p_n(1-p_n)/2+O_z(k^{-1/2})}$，余项对 $p_n\in[0,1]$ 一致。由于随机的 $k$ 趋于无穷依概率，条件特征函数趋向方差 $p_*(1-p_*)$ 的中心正态特征函数，且有界，故取均值后也收敛。再用 $\sqrt{nq(t_n)/N_n}\to1$ 换回确定的归一尺度。对 $-\log p/\log b$ 作一阶展开，导数在 $p_*$ 为 $-1/(p_*\log b)$，给（37.5）及最后的中心替换条件。

这里用于推断的是较低阈值上实际取得的共同越界数量，不是全体观测对数量。两个阈值嵌套，较高阈值计数是较低阈值样本中进一步筛出来的，不能把这两个比例当作独立样本的比例误差相加。

## 37.3 阈值往上抬会减少偏差，也会减少可用样本

在这一显式模型中，由（37.2）可写
$$
 q(t)=C_\gamma t^{-\gamma}(1+O(t^{-\delta})),\qquad
 \delta=
 \begin{cases}
 |\beta-2\alpha|,&\beta\ne2\alpha,\\
 2\alpha,&\beta=2\alpha,
 \end{cases}
 \tag{37.6}
$$
其中 $C_\gamma=1$ 在非临界情形，$C_\gamma=2$ 在临界情形。非临界时，两主幂次之间的差给第一修正阶；共同与独立同时发生而被扣掉的一项指数是 $\beta+2\alpha$，更大。临界时，两项主幂次直接相加，剩下的修正相对指数为 $2\alpha$。代入 $q(bt)/q(t)$，在固定 $b>1$ 下得到 $\gamma_n-\gamma=O(t_n^{-\delta})$。

因此一个同时让抽样波动与近似偏差缩小的渐近选择是
$$
 nq(t_n)\to\infty,\qquad n t_n^{-\gamma-2\delta}\to0.
 \tag{37.7}
$$
第二个条件与（37.6）一起保证（37.5）的中心可换成 $\gamma$。例如取 $t_n=n^a$，任何 $1/(\gamma+2\delta)<a<1/\gamma$ 都满足这两个要求。若 $\beta$ 非常靠近但不等于 $2\alpha$，$\delta$ 小，两条要求之间的可选范围很窄；在恰好相等的模型里，首项相加、偏差阶又不同。这是固定模型的比较，不能据此宣称对临界线附近的所有模型都有统一准确的区间。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 在独立冲击来源 $\{Z\le t,A>t,B>t\}$ 中取 $\alpha=2$，求 $R\le1/2$ 的条件概率和 $R$ 的条件期望。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 若 $\beta=2\alpha$，求在 $M>t$ 条件下 $R\le3/4$ 的极限概率。写出比值极限律在 1 的原子质量。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 取 $\alpha=1,\beta=2$。由（37.3）写出 $X=Y$ 且双点越界的精确概率，并同（37.2）作比得到条件平局的极限。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 取 $\alpha=1,\beta=1.7$。确定（37.6）的 $\gamma,\delta$，判断阈值 $t_n=\sqrt n$ 是否满足（37.7）。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 两个阈值相差倍率 $b=2$，观测到较低层的共同越界 100 次，更高层的共同越界 40 次。求（37.4）的估计值，并用以观察计数代替理论量的条件二项近似，计算其标准误差。

</div>
