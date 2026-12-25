# 第二十五章　完全图的复制与重置竞争时，颜色比例怎样分布

上一章从祖先与重置的先后关系得到了平稳相关。完全图还允许把整套高维状态压缩为一种颜色的个数，并算出它的全部平稳分布。由此能看到三种不同情形：重置太少时，群体近于随机共识；在合适尺度上，颜色比例会收敛到一整条 Beta 分布；重置相对充足时，总体比例集中，但它的误差仍然不等于独立站点的误差。

## 25.1 计数链把所有配置的变化合并在一起

取 $N\ge2$ 个站点。每站以总率 $\kappa>0$ 复制另一个均匀选择的站点，各自以速率 $\eta>0$ 重置成 Bernoulli$(p)$，其中 $0<p<1$。这就是[上一章](24_noisy_voter_stationarity_and_killed_coalescence.md)取 $q_{ij}=\kappa/(N-1)$ 的情形。记 1 色的个数为 $K$。若 $K=k$，一个零站点复制到 1 的速率是 $\kappa k/(N-1)$、重置为 1 的速率是 $\eta p$；乘零站点数即为整体上跳率。整体下跳率同理为
$$
 \lambda_k=(N-k)\left(\frac{\kappa k}{N-1}+\eta p\right),\qquad
 \mu_k=k\left(\frac{\kappa(N-k)}{N-1}+\eta(1-p)\right).
 \tag{25.1}
$$
这些速率只依赖 $k$，所以计数本身是一条有限出生死亡链。设
$$
 \theta_N=\frac{\eta(N-1)}{\kappa},\qquad
 \alpha_N=p\theta_N,\qquad \beta_N=(1-p)\theta_N .
 \tag{25.2}
$$
使用 Beta 积分 $B(a,b)=\int_0^1 t^{a-1}(1-t)^{b-1}\,dt$。

**定理 25.1（Beta–二项平稳律）。** 在全系统的唯一平稳律下，
$$
 \mathbb P(K=k)=\binom{N}{k}
       \frac{B(k+\alpha_N,N-k+\beta_N)}{B(\alpha_N,\beta_N)},
       \qquad k=0,\ldots,N .
 \tag{25.3}
$$
更具体地，可以先抽 $\Theta_N\sim\operatorname{Beta}(\alpha_N,\beta_N)$，再令各站点给定 $\Theta_N$ 独立、各为 Bernoulli$(\Theta_N)$，得到同一个完整平稳配置律。

**证明。** （25.3）的非负权重和为一：它们是在同一 Beta 密度下对各二项概率作混合，而二项概率逐点加和为 1。相邻两项的概率比按 Beta 积分递推为
$$
 \frac{\mathbb P(K=k+1)}{\mathbb P(K=k)}
 =\frac{N-k}{k+1}\frac{k+\alpha_N}{N-k-1+\beta_N}
 =\frac{\lambda_k}{\mu_{k+1}}.
$$
这个相邻流量相等式给计数链的平稳分布；边界之间的上、下行均可能，因为 $\eta>0$ 且 $p\in(0,1)$，所以有限计数链不可约，平稳分布唯一。另一方面，完整配置的平稳律在任意站点置换下不变：生成元本身有该对称性，置换平稳分布仍平稳，再用上一章的唯一性。给定 $K=k$，所有含 $k$ 个 1 的配置处于同一置换轨道，且概率相等；上述混合产生的配置律也具有同一个计数律和条件均匀性，故两者相同。

## 25.2 不能把站点数当成相互独立的观测次数

**命题 25.2（相关与比例方差的精确式）。** 对任意不同站点 $i,j$，
$$
 \begin{aligned}
 \mathbb E[K/N]&=p,\\
 \operatorname{Cov}(\xi(i),\xi(j))&=\frac{p(1-p)}{1+\theta_N},\\
 \operatorname{Var}(K/N)&=\frac{p(1-p)(N+\theta_N)}{N(1+\theta_N)}.
 \end{aligned}
 \tag{25.4}
$$

**证明。** Beta 积分递推给 $\mathbb E\Theta_N=p$、$\operatorname{Var}(\Theta_N)=p(1-p)/(1+\theta_N)$。给定 $\Theta_N$，不同站点独立且条件均值同为 $\Theta_N$，所以交叉协方差正是 $\operatorname{Var}(\Theta_N)$。每站边际方差是 $p(1-p)$，将 $N$ 个方差和 $N(N-1)$ 个交叉协方差求和并除以 $N^2$，给第三式；均值由站点边际得到。

也可独立地用祖先线检查：两个不同站点的祖先在相遇之前，以固定总率 $2\kappa/(N-1)$ 发生相遇。因为任一祖先在每次跳时对准另一只所在站的概率恒为 $1/(N-1)$，任何仍未合并的其他跳转都不改变该速率。于是相遇时间为此速率的指数变量（未相遇概率满足以该常数为衰减率的微分方程），代（24.3）的折扣给 $1/(1+\theta_N)$。这和从完整平稳律计算出的相关吻合。

## 25.3 重置率随站点数变化会看到三种平衡

现在允许 $\eta$ 随 $N$ 变，仍令 $\theta_N=\eta(N-1)/\kappa$，$p$ 固定。

**定理 25.3（比例的三种极限）。** 当 $N\to\infty$，分别有
$$
 \begin{array}{ll}
 \theta_N\to0:& K/N\ \Longrightarrow\ (1-p)\delta_0+p\delta_1,\\
 \theta_N\to\theta\in(0,\infty):&
 K/N\ \Longrightarrow\ \operatorname{Beta}(p\theta,(1-p)\theta),\\
 \theta_N\to\infty:& K/N\ \longrightarrow p\quad\text{依概率}.
 \end{array}
 \tag{25.5}
$$

**证明。** 条件于 $\Theta_N$，有 $\mathbb E(K/N\mid\Theta_N)=\Theta_N$，条件方差为 $\Theta_N(1-\Theta_N)/N\le1/(4N)$。故 $K/N-\Theta_N\to0$ 依概率，只需看 $\Theta_N$。若 $\theta_N\to0$，则 $\mathbb E[\Theta_N(1-\Theta_N)]=p(1-p)\theta_N/(1+\theta_N)\to0$。在任何固定的闭内部子区间，此二次函数有严格正下界，所以极限质量只能在端点；均值固定为 $p$，端点权重唯一。若参数趋向有限正值，各 Beta 密度逐点收敛，可取一个较小且正的参数下界 $c$，用常数倍 $t^{c-1}(1-t)^{c-1}$ 控制两端，得 Beta 极限。若 $\theta_N\to\infty$，方差趋零、均值为 $p$，由 Chebyshev 界集中。三种情形再加回趋零的条件采样误差即得。

这解释了为什么“每个站点重置极少”并不必然等于“整体近乎共识”。要看的是 $\eta$ 对祖先相遇速率的比例；例如 $\eta$ 与 $1/N$ 同阶时，整体的长期波动仍可有非退化连续分布。

## 25.4 固定重置率下，集中以后仍有额外波动

**推论 25.4（每站有正重置率时的中央极限）。** 若 $\theta_N/N\to \gamma\in(0,\infty)$，则
$$
 \sqrt N(K/N-p)\ \Longrightarrow\
 N\!\left(0,p(1-p)(1+\gamma^{-1})\right).
 \tag{25.6}
$$
若 $\kappa,\eta$ 都固定，则 $\gamma=\eta/\kappa$。

**证明。** 可将 $\Theta_N$ 表为 $A_N/(A_N+B_N)$，其中 $A_N,B_N$ 是独立的单位尺度 Gamma 变量，形状参数分别为 $p\theta_N,(1-p)\theta_N$。这一表示由变换总和 $s=A_N+B_N$ 与比例 $t=A_N/s$ 的 Jacobian 为 $s$ 得到。形状为 $a$ 的单位尺度 Gamma 变量 $A$ 在 $a\to\infty$ 时，$(A-a)/\sqrt a\Rightarrow N(0,1)$：其矩生成函数为 $e^{-z\sqrt a}(1-z/\sqrt a)^{-a}$，对固定 $z$ 的对数趋 $z^2/2$。分别用于两变量，再在比率中作一阶展开，得
$$
 \sqrt{\theta_N}(\Theta_N-p)
 =(1-p)\frac{A_N-p\theta_N}{\sqrt{\theta_N}}
  -p\frac{B_N-(1-p)\theta_N}{\sqrt{\theta_N}}+o_{\mathbb P}(1)
 \ \Longrightarrow\ N(0,p(1-p)).
$$
因此乘尺度转化 $\sqrt{N/\theta_N}$，条件概率的波动极限方差为 $p(1-p)/\gamma$。

另一方面，给定 $\Theta_N=t$，$\sqrt N(K/N-t)$ 是 $N$ 个独立 Bernoulli$(t)$ 的中心化和。其条件特征函数在固定实数 $z$ 处为
$$
 \left[e^{-\mathrm i zt/\sqrt N}(1-t+t e^{\mathrm i z/\sqrt N})\right]^N
 =\exp\!\left(-z^2t(1-t)/2+O_z(N^{-1/2})\right),
$$
由 Taylor 展开得到，因 $0\le t\le1$，余项可以一致控制。由 $\Theta_N\to p$ 依概率，条件特征函数趋向 $e^{-z^2p(1-p)/2}$，也因有界而在平均绝对误差下趋零。把这个条件函数乘 $\sqrt N(\Theta_N-p)$ 的特征因子再取均值，得到两个波动的联合特征函数在极限中分解为两份独立正态的特征函数。将二者相加得（25.6）。额外的 $1/\gamma$ 不是单个站点的方差增加，而是有限图上共享的平衡颜色比例仍在波动。

## 习题

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** $N=3,\kappa=2,\eta=1,p=1/2$。求依次为 $0,1,2,3$ 个 1 色站点的平稳概率。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** 取 $p=1/2,\kappa=1,\eta=2/(N-1)$。求计数分布、比例方差以及它随 $N$ 增大时的极限分布。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 若固定 $\kappa=4,\eta=1/2,p=1/4$，求 $\sqrt N(K/N-p)$ 的极限方差，并比较独立站点基准。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 对 $0<d<1/2$，用 $\mathbb E[(K/N)(1-K/N)]$ 给比例落在 $[d,1-d]$ 的概率界，再说明 $\theta_N\to0$ 时内部质量为什么消失。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 固定 $N$、$\eta>0$、$p\in(0,1)$。令 $\kappa\downarrow0$。不使用（25.5）的 $N\to\infty$ 前提，证明计数的平稳分布趋向 $\operatorname{Binomial}(N,p)$，并解释 $\kappa=0$ 时的动力学。

</div>
