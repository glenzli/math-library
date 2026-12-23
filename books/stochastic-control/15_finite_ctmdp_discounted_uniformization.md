# 第十五章　把连续时间的维护决策放上同一个随机时钟

一台设备正常运转时每小时可能发生故障；故障后可以慢修，也可以加钱快修。和第一至四章按轮决策的模型不同，这里既没有固定长短的一轮，也不能直接比较两种维修动作的“每轮成本”：动作改了恢复速率，等待多久也跟着变。一个统一的随机时钟能保留真实状态在每个时刻的分布，却允许我们用熟悉的离散 Bellman 更新找最优值。本章推导这个换算，并用连续时间的验证式说明：即使允许在两次状态跳转之间重新选择动作，也不能比算出的最优策略更省钱。

## 15.1　连续时间的成本与跳转

状态集 $E$ 有限，各状态 $i$ 有非空的有限动作集 $A_i$。在状态 $i$ 选动作 $a$，到 $j\ne i$ 的瞬时跳转速率为 $q_{ij}(a)\ge0$；记 $q_{ii}(a)=-\sum_{j\ne i}q_{ij}(a)$，并写
$$
Q^a w(i)=\sum_{j\ne i}q_{ij}(a)\bigl(w(j)-w(i)\bigr)
$$
表示该状态-动作对的生成元作用。不要求同一个动作在所有状态都合法。实数 $c_i(a)$ 是单位时间成本，可正可负；有限状态动作保证它有界。策略可用当前状态和以往历史作决策，但不能利用即将发生的跳转或随机标记。具体取可预测的动作过程 $A_t\in A_{X_{t-}}$，包括由当前状态的左极限选择动作的固定规则。

对折现率 $\rho>0$，从 $i$ 出发的目标是
$$
v_\rho(i)=\inf_A\mathbb E_i^A\int_0^\infty e^{-\rho t}c_{X_{t-}}(A_t)\,dt .
$$
有限性给出 $|v_\rho(i)|\le C/\rho$，其中 $C=\max_{i,a}|c_i(a)|$。这里积分按实际经过的时间计费；狄拉克式的跳转收费不是本章的模型。

## 15.2　统一速率：把没跳转也记作一次抽签

选定 $\Lambda>0$，使 $\Lambda\ge\max_{i,a}\sum_{j\ne i}q_{ij}(a)$。设置共同的速率 $\Lambda$ Poisson 时钟，每次响起时，从当前行按
$$
P^a_{ij}=\begin{cases}
q_{ij}(a)/\Lambda,&j\ne i,\\
1-\sum_{\ell\ne i}q_{i\ell}(a)/\Lambda,&j=i
\end{cases}
$$
抽下一状态。抽中自身就继续待在原状态。这样到 $j\ne i$ 的条件强度是 $\Lambda P^a_{ij}=q_{ij}(a)$，与原模型相符。每段有限时间的真实跳数至多为时钟响的次数，所以不会在有限时间积累无限次跳转。构造时每次抽签用独立于历史的随机标记，并在看见这个标记前确定此次动作。

若在下一次钟响前一直采用同一动作 $a$，响铃时刻 $S$ 服从 $\operatorname{Exp}(\Lambda)$。此段折现成本的期望与下段的折扣分别为
$$
\mathbb E\int_0^S e^{-\rho t}c_i(a)\,dt
=\int_0^\infty c_i(a)e^{-(\rho+\Lambda)t}\,dt
=\frac{c_i(a)}{\rho+\Lambda},
\qquad
\mathbb E e^{-\rho S}=\frac{\Lambda}{\rho+\Lambda}=:\beta .
$$
因此得到折扣 Bellman 算子
$$
(T_\rho w)(i)=\min_{a\in A_i}\left\{\frac{c_i(a)}{\rho+\Lambda}
+\beta\sum_jP^a_{ij}w(j)\right\}.
$$
各行都是概率表，取最小值不会把最大差放大；于是 $\|T_\rho u-T_\rho w\|_\infty\le\beta\|u-w\|_\infty$，且 $\beta<1$。不动点 $u_\rho$ 存在且唯一，反复更新即可逼近。把不动点式乘以 $\rho+\Lambda$，再把与动作无关的 $\Lambda u_\rho(i)$ 减掉，便得
$$
\rho u_\rho(i)=\min_{a\in A_i}\{c_i(a)+Q^a u_\rho(i)\} .
$$

## 15.3　验证：不按响铃时刻决策也不能把成本压低

单靠上面的逐轮解释，只覆盖响铃之间不改动作的策略。现在把结论推到第一节允许的全部策略。每次响铃带来的 $w$ 的条件平均改变量是 $\sum_jP^a_{ij}(w(j)-w(i))$；乘以强度 $\Lambda$ 正好是 $Q^a w(i)$。因此跳增量之和减掉此漂移的时间积分是鞅。对 $e^{-\rho t}w(X_t)$ 使用确定性折息因子的乘积公式并取期望，得到
$$
\mathbb E_i^A[e^{-\rho T}w(X_T)]-w(i)
=\mathbb E_i^A\int_0^T e^{-\rho t}
 \bigl[Q^{A_t}w(X_{t-})-\rho w(X_{t-})\bigr]\,dt .
$$
所有函数在有限状态集上有界，时钟在有限窗口内也有有限期望响铃次数，因此这里确实可以取期望。

对 $w=u_\rho$，由最小值关系，所有合法动作均满足 $c_i(a)+Q^a u_\rho(i)-\rho u_\rho(i)\ge0$。加上成本积分便得到
$$
u_\rho(i)\le \mathbb E_i^A\int_0^T e^{-\rho t}c_{X_{t-}}(A_t)\,dt
    +\mathbb E_i^A[e^{-\rho T}u_\rho(X_T)].
$$
让 $T$ 趋于无穷，末端项趋于零，成本积分按可积上界收敛。每个状态选一个实现最小式的动作，构成确定性的平稳反馈，这时逐点不等式取等，整个比较也取等。故 $u_\rho=v_\rho$，并且该反馈在所有上述可预测策略中达到最优。这个验证也说明改变可用的辅助时钟速率 $\Lambda$ 不改变连续时间的最优值。

## 15.4　用一次残差计算检查整张值表

对于一张试算表 $w$，定义
$$
R_\rho(w)(i)=\min_a\{c_i(a)+Q^aw(i)\}-\rho w(i).
$$
它等于 $(\rho+\Lambda)(T_\rho w-w)(i)$。由收缩，
$\|w-v_\rho\|_\infty\le\|T_\rho w-w\|_\infty+\beta\|w-v_\rho\|_\infty$，所以
$$
\|w-v_\rho\|_\infty\le \frac{\|R_\rho(w)\|_\infty}{\rho}.
$$
残差看起来小，不等于绝对值表误差就小；当 $\rho$ 很小时，上界中的 $1/\rho$ 会放大它。下一章会另外控制值表中去掉公共常数后的部分。

历史上这类统一时钟的构造见 S. A. Lippman 的 [Applying a New Device in the Optimization of Exponential Queuing Systems](https://doi.org/10.1287/opre.23.4.687)（1975）。

## 习题

<div data-mb-exercise="ch15-ex01">

**15.1** 两状态、每个状态只有一个动作，速率 $q_{01}=2,q_{10}=1$，成本率 $c_0=0,c_1=1$，折现率 $\rho=1$。直接解连续时间 Bellman 方程，算出从两状态启动的成本。

</div>

<div data-mb-exercise="ch15-ex02">

**15.2** 保持上一题的状态 $0$；在状态 $1$，慢修用 $(q_{10},c_1)=(1,1)$，快修用 $(3,4/3)$。仍取 $\rho=1$。先试算一直快修的值，再验证它是不是最优值。

</div>

<div data-mb-exercise="ch15-ex03">

**15.3** 对 15.2 取 $\Lambda=3$，写出三张合法状态-动作行的概率、统一时钟的折扣，与慢修和快修的单轮期望成本。慢修时一轮结束是否必定修好？

</div>

<div data-mb-exercise="ch15-ex04">

**15.4** 对 15.1，把 $w=(1/2,1/2)$ 当作试算表。用正文的残差给误差上界，并与最大范数下的实际误差比较。

</div>

<div data-mb-exercise="ch15-ex05">

**15.5** 每个状态及动作的成本率都增加同一个实常数 $k$。求最优值的改变量，解释哪些策略仍然最优。

</div>
