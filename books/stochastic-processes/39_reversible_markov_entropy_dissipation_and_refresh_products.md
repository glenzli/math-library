# 第三十九章　马尔可夫链走向平稳时，概率密度的熵怎样一点点消失

设一个系统从某个固定状态开始，每时每刻都在变得更接近平稳。谱隙能控制平方偏差，但如果某些状态在平稳时本就很少见，直接报各格概率的平方差，并不能说明对这些状态的相对偏差。本章转而度量相对于平稳律的熵：先算它的瞬时减少率，再看为何多个独立部件一起更新时，熵估计并不需要为部件个数多损失一个收缩倍数。

## 39.1 用平稳律作参考测量

设 $Q=(q_{xy})$ 是有限、不可约的连续时间生成元。对 $x\ne y$，$q_{xy}\ge0$，且行和为零。平稳律 $\pi$ 各项为正；假定可逆，即 $\pi_xq_{xy}=\pi_yq_{yx}$。令 $P_t=e^{tQ}$，$\mu_t=\mu_0P_t$，以及密度 $f_t(x)=\mu_t(x)/\pi_x$。可逆使密度演化也写成 $f_t=P_tf_0$（把函数记为列向量）；否则密度一般由在 $\pi$ 内积下的伴随算子推动。

对非负函数 $f$，定义
$$
 \operatorname{Ent}_\pi(f)=\pi(f\log f)-\pi(f)\log\pi(f),\qquad 0\log0=0 .
$$
这里 $\pi(h)=\sum_x\pi_xh(x)$。若 $\pi(f)=1$，便是概率 $\mu(x)=\pi_x f(x)$ 相对于 $\pi$ 的 KL 散度。场上的对称能量为
$$
 \mathcal E(g,h)=\frac12\sum_{x,y}\pi_xq_{xy}
            (g(y)-g(x))(h(y)-h(x))=-\pi(gQh).
 \tag{39.1}
$$
最后等号展开后用详细平衡交换 $x,y$ 即得。$t>0$ 时不可约有限链的密度处处为正：从某个初始有正质量的状态沿一条正速率路径跳到目标，在时间 $t$ 前完成指定有限次跳跃并停住的概率大于零。

**命题 39.1（相对熵的耗散）。** 对 $t>0$，
$$
 \frac{d}{dt}\operatorname{Ent}_\pi(f_t)
      =-\mathcal E(f_t,\log f_t)\le0 .
 \tag{39.2}
$$

**证明。** 因为 $\pi(f_t)=1$，求导时来自 $(f\log f)'$ 中的常数项积分为零；余下 $\pi((Qf_t)\log f_t)$，用（39.1）和对称性化为（39.2）。每个边上的 $f_t$ 差与 $\log f_t$ 差同号，所以耗散非负。相比之下，$\frac d{dt}\pi[(f_t-1)^2]=-2\mathcal E(f_t,f_t)$；两个量看的是同一批边，却按不同方式给边差加权。

## 39.2 从耗散不等式得到收敛速度

若存在 $\rho>0$ 使所有正密度 $f$ 满足
$$
  \rho\,\operatorname{Ent}_\pi(f)\le\mathcal E(f,\log f),
  \tag{39.3}
$$
则称 $\rho$ 为本章约定下可用的修正对数 Sobolev 速率。将（39.3）代入（39.2）并积分，给
$$
 \operatorname{Ent}_\pi(f_t)\le e^{-\rho t}\operatorname{Ent}_\pi(f_0).
 \tag{39.4}
$$
若初始密度含零，先从任意正时间开始用不等式，再由有限状态上 $r\log r$ 在零处连续令起始时间降回 0。

用全变差 $\|\mu-\pi\|_{\rm TV}=\sup_A|\mu(A)-\pi(A)|$ 可从（39.4）读出概率误差不超过 $\sqrt{\operatorname{Ent}_\pi(f_0)/2}\,e^{-\rho t/2}$。简短证明是选实现全变差的事件 $A$，按 $A,A^c$ 合并各格，由对数和不等式，熵不小于相应二项分布的相对熵。后者作为第一参数 $a=\mu(A)$ 的函数，在 $a=\pi(A)$ 处值和导数都为零，二阶导数为 $1/[a(1-a)]\ge4$，故至少 $2(\mu(A)-\pi(A))^2$；端点用连续性。点初态 $x$ 的初始熵恰为 $\log(1/\pi_x)$。

## 39.3 独立刷新部件：熵可以按坐标累加估计

设平稳律 $\pi=\bigotimes_{i=1}^d\pi_i$，每个坐标 $i$ 独立以速率 $\alpha_i>0$ 被刷新，刷新为从 $\pi_i$ 重新抽的值。记 $\mathbb E_i$ 是只对坐标 $i$ 平均，其余坐标固定，$\mathbb E_{-i}$ 是对其余坐标平均。生成元 $Q=\sum_i\alpha_i(\mathbb E_i-I)$；相应的耗散贡献为
$$
 \mathcal E_i(f,\log f)=\alpha_i\mathbb E_{-i}\!
       \left[\mathbb E_i(f\log f)-(\mathbb E_i f)(\mathbb E_i\log f)\right]
       \ge\alpha_i\,\mathbb E_{-i}\!\left[\operatorname{Ent}_{\pi_i}(f)\right].
 \tag{39.5}
$$
不等式用了对数的凹性 $\mathbb E_i\log f\le\log(\mathbb E_i f)$。而乘积律上有熵张量化
$$
 \operatorname{Ent}_\pi(f)\le\sum_i\mathbb E_{-i}\operatorname{Ent}_{\pi_i}(f).
 \tag{39.6}
$$
为了说明这一步，对两个变量按定义拆成第一坐标的条件熵的平均，加上第二坐标中“先对第一坐标平均后的函数”的熵。后一个不超过第二坐标条件熵对第一坐标的平均，因为函数 $f\mapsto\operatorname{Ent}(f)$ 是凸的。对正函数其沿方向 $h$ 的二阶导数为 $\pi(h^2/f)-\pi(h)^2/\pi(f)\ge0$，由柯西–施瓦茨得证；一般非负函数由连续性。重复这个拆分即得（39.6）。

由（39.5）和（39.6），（39.3）可取 $\rho=\min_i\alpha_i$；这不声称是最佳常数，却说明把速率相同的若干部件并在一起，不必把这个速率再除以维数。下一章会引入作用于平方函数的另一种对数 Sobolev 不等式，它控制的是半群改变范数的能力。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 对称两状态链在两方向的跳率均为 $\lambda$，平稳律各为 $1/2$。若 $f_0=(1+h,1-h)$，$|h|<1$，写出 $f_t$，并直接微分验证（39.2）的耗散系数。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 对正密度 $f$，用 $\log u\le u-1$ 证明 $\operatorname{Ent}_\pi(f)\le\pi[(f-1)^2]$。这是否说明两者沿链衰减时有完全相同的瞬时变化率？

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 两个独立刷新坐标，密度取 $f(x,y)=g(x)h(y)$，各因子是相应坐标的正密度。证明总熵等于两个边际熵之和，并检查（39.6）是否取等。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** $d$ 个坐标各有 4 个等可能值，每个坐标刷新率都至少为 $\alpha$。从一个固定点出发，用本章熵界给出总变差降至 $\epsilon\in(0,1)$ 的一个充分时间。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 取非零零均值函数 $g$，以 $f=1+\varepsilon g$ 作小扰动。展开（39.3）两边至二阶，说明可用的 $\rho$ 不可能超过两倍谱隙，其中谱隙按 $\inf_{\pi(g)=0,\,g\ne0}\mathcal E(g,g)/\pi(g^2)$ 定义。

</div>
