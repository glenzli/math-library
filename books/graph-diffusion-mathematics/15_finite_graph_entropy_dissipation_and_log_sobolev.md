# 第十五章　图上的热越走越匀，熵究竟以什么速度下降

在一张有限图上，一团概率质量刚开始可能全挤在一个顶点。谱隙告诉我们小偏差在平均平方意义下怎样消失，却不能直接解释密度为零的邻点开始接到质量时，熵为何下降得特别快。要回答这个问题，应先写清每条边上的熵耗散，再区分控制平方与控制对数的两种不等式。

## 15.1　用平稳测度读密度，用导通率在边上计量

设有限状态集 $S$ 至少有两个点，连续时间游走的跳率 $q_{ij}\ge0$（$i\ne j$）使图连通。取正概率 $\pi$，假设 $\pi_iq_{ij}=\pi_jq_{ji}$。定义
$$
Lg(i)=\sum_{j\ne i}q_{ij}(g(j)-g(i)),\qquad P_t=e^{tL},\qquad
\mathcal E(g,h)=-\langle g,Lh\rangle_\pi.
$$
这里 $\langle g,h\rangle_\pi=\sum_i\pi_i g(i)h(i)$，另记 $\pi g=\sum_i\pi_i g(i)$。由可逆性把 $(i,j)$ 与 $(j,i)$ 配对，得到
$$
\mathcal E(g,h)
=\frac12\sum_{i\ne j}\pi_iq_{ij}\,(g(i)-g(j))(h(i)-h(j)).
\tag{15.1}
$$
因此 $L$ 关于 $\pi$ 自伴，而 $\pi P_t=\pi$。若初始概率对 $\pi$ 的密度是 $f_0$（即 $f_0\ge0$、$\pi f_0=1$），时刻 $t$ 的密度为 $f_t=P_t f_0$；对任意测试 $g$，这由 $\langle f_0,P_tg\rangle_\pi=\langle P_tf_0,g\rangle_\pi$ 读出。

为什么 $P_t$ 为随机核，而且 $t>0$ 时 $f_t$ 处处为正？取 $\beta>\max_i\sum_{j\ne i}q_{ij}$，则 $R=I+L/\beta$ 是随机矩阵，
$$
P_t=e^{-\beta t}\sum_{k\ge0}\frac{(\beta t)^k}{k!}R^k .
$$
每条边有正跳率，沿任意连接路径对应的某一项为正。因此 $P_t(i,j)>0$，使所有非零非负密度在正时间变为严格正。我们不会在密度初始为零的点直接求 $\log f_0$。

## 15.2　沿热方程微分，边上出现的是对数差

对 $h\ge0$ 定义
$$
\operatorname{Ent}_\pi(h)=\pi(h\log h)-(\pi h)\log(\pi h),\qquad 0\log0=0.
$$
它在密度归一时就是相对熵；对非负 $h$ 一般是同次的，即 $\operatorname{Ent}_\pi(ch)=c\operatorname{Ent}_\pi(h)$（$c>0$）。由 $s\log s$ 的严格凸性，熵非负，且仅在 $h$ 恒定时为零。

**命题 15.1（熵耗散恒等式）。** 对上面的 $f_t$、$t>0$，
$$
\frac{d}{dt}\operatorname{Ent}_\pi(f_t)=-\mathcal E(f_t,\log f_t).
\tag{15.2}
$$

**证明。** 因 $\pi f_t=1$ 及 $\pi Lf_t=0$，微分得到 $\pi((Lf_t)\log f_t)$；用自伴性即为所述右端。由 (15.1) 和对数单调，右端非正。注意耗散等于一列边上的「密度差乘对数差」，并不等于密度差平方。

定义本章常数（所有下确界跳过常函数或零分母）：
$$
\lambda=\inf_g\frac{\mathcal E(g,g)}{\operatorname{Var}_\pi(g)},\qquad
\alpha=\inf_{g\ge0}\frac{\mathcal E(g,g)}{\operatorname{Ent}_\pi(g^2)},\qquad
\rho=\inf_{f>0}\frac{\mathcal E(f,\log f)}{\operatorname{Ent}_\pi(f)} .
\tag{15.3}
$$
$\lambda$ 是[谱隙](10_normalized_spectral_gap_and_cheeger_bounds.md)在该生成元下的版本。含 $\alpha$ 的是对数 Sobolev 不等式，含 $\rho$ 的是修正对数 Sobolev 不等式；文献常把因子 $2$ 或 $4$ 吸收进常数，下面的结论均按 (15.3) 归一。任意实 $g$ 可取 $|g|$，因 $\mathcal E(|g|,|g|)\le\mathcal E(g,g)$ 且 $g^2$ 不变，所以 $\alpha$ 对实 $g$ 也给同一不等式。

**定理 15.2（常数比较与熵混合）。** 上述常数满足 $0<4\alpha\le\rho\le2\lambda$ 与 $\alpha\le\lambda/2$。对归一密度和 $t\ge0$，
$$
\operatorname{Ent}_\pi(f_t)\le e^{-\rho t}\operatorname{Ent}_\pi(f_0),\qquad
\frac12\sum_i\pi_i|f_t(i)-1|\le
\sqrt{\operatorname{Ent}_\pi(f_t)/2}.
\tag{15.4}
$$

**证明。** 连通性使 $\mathcal E(g,g)=0$ 只在常函数成立；在有限维的零均值单位球上取最小值，得 $\lambda>0$。为见 $\alpha>0$，归一 $g\ge0$ 且 $\pi(g^2)=1$，于是 $0\le g\le M=(\min_i\pi_i)^{-1/2}$。函数 $s^2\log(s^2)-s^2+1$ 在 $[0,M]$ 上由 $C_M(s-1)^2$ 控制：二者的比值在 $s=1$ 有有限极限 $2$，在其他点连续。因此
$$
\operatorname{Ent}_\pi(g^2)\le C_M\pi((g-1)^2)
=2 C_M(1-\pi g)\le2C_M\operatorname{Var}_\pi(g).
$$
最后一步用 $0\le\pi g\le1$ 与 $\operatorname{Var}_\pi(g)=1-(\pi g)^2$。故 $\alpha\ge\lambda/(2C_M)>0$。

若 $0<a<b$，Cauchy–Schwarz 给
$$
(b-a)(\log b-\log a)
=\left(\int_a^b1\,ds\right)\left(\int_a^b\frac{1}{s}\,ds\right)
\ge\left(\int_a^b\frac{1}{\sqrt s}\,ds\right)^2
=4(\sqrt b-\sqrt a)^2 .
$$
在每条边用它，得 $\mathcal E(f,\log f)\ge4\mathcal E(\sqrt f,\sqrt f)\ge4\alpha\operatorname{Ent}_\pi(f)$。另一方面，取 $\pi h=0$、$h$ 非零，令 $f=1+\varepsilon h$。Taylor 展开给 $\operatorname{Ent}_\pi(f)=\varepsilon^2\pi(h^2)/2+O(\varepsilon^3)$，$\mathcal E(f,\log f)=\varepsilon^2\mathcal E(h,h)+O(\varepsilon^3)$；在谱隙方向令 $\varepsilon\to0$，得 $\rho\le2\lambda$。如果将 $g=1+\varepsilon h$ 代入 $\alpha$ 的比值，则 $\operatorname{Ent}_\pi(g^2)=2\varepsilon^2\pi(h^2)+O(\varepsilon^3)$，同样给 $\alpha\le\lambda/2$。

把 $\rho$ 的定义代入 (15.2) 后求解微分不等式，即得第一条 (15.4)。从正时刻下推到零只用熵在闭的非负有限维锥上连续。第二条可由二点分组直接得到：取 $A=\{i:f(i)>1\}$，记 $p=\sum_{i\in A}\pi_i f(i)$、$q=\pi(A)$，其差就是总变差距离。分别在 $A$ 与补集上用 Jensen，把相对熵下界为 $p\log(p/q)+(1-p)\log((1-p)/(1-q))$。对固定 $0<q<1$，此函数在 $p=q$ 值和一阶导数均为零，二阶导数为 $1/[p(1-p)]\ge4$，故至少为 $2(p-q)^2$。端点由连续性处理，若 $A$ 为空则距离已为零。这给出所需的 Pinsker 界。

## 15.3　两点例：谱的近似在这里正好给锐常数

**命题 15.3（对称两点游走）。** 两点每向跳率均为 $r>0$、$\pi=(1/2,1/2)$ 时，$\lambda=2r$、$\alpha=r$、$\rho=4r$。

**证明。** $L$ 的两个模为常向量与反对称向量，后者特征值为 $-2r$。对 $g\ge0$ 令 $\pi(g^2)=1$，交换两点后写 $g^2=(1+s,1-s)$，$s\in[0,1]$。则
$$
H(s)=\operatorname{Ent}_\pi(g^2)=\tfrac12[(1+s)\log(1+s)+(1-s)\log(1-s)],\qquad
\mathcal E(g,g)=r(1-\sqrt{1-s^2}).
$$
在 $0<s<1$，$H'(s)=\tfrac12\log((1+s)/(1-s))$；$(1-\sqrt{1-s^2})'=s/\sqrt{1-s^2}$。原来的两个函数在零点的值和一阶导数都相同，第二个函数的二阶导数 $(1-s^2)^{-3/2}$ 不小于 $H''(s)=(1-s^2)^{-1}$，故 $H(s)\le1-\sqrt{1-s^2}$，端点也由连续性成立。于是 $\alpha\ge r$；上节的 $\alpha\le\lambda/2$ 给等号，再用 $4\alpha\le\rho\le2\lambda$ 得 $\rho=4r$。[下一章](16_graph_hypercontractivity_and_log_sobolev_tensorization.md)将说明为什么这个锐常数可以直接搬到任意维的两点乘积图，而不用重估指数多的状态。

## 习题

<div data-mb-exercise="ch15-ex01">

**习题 15.1。** 两点游走的跳率从 $0$ 到 $1$ 为 $a>0$，从 $1$ 到 $0$ 为 $b>0$。求平稳概率、边导通率、谱隙与 $P_t$ 在零均值函数上的作用。指出这还不能直接读出 $\alpha$ 的结论。

</div>

<div data-mb-exercise="ch15-ex02">

**习题 15.2。** 在均匀分布的三点路径上，每相邻方向跳率均为 $r>0$。对密度 $f=(1+s,1,1-s)$（$0<s<1$）求 $\operatorname{Ent}_\pi(f)$、$\mathcal E(f,\log f)$，并算它们之比在 $s\downarrow0$ 的极限。验证此极限与路径的谱隙约束一致。

</div>

<div data-mb-exercise="ch15-ex03">

**习题 15.3。** 若从 $i$ 到 $j\ne i$ 在正率图中的最少步数为 $\ell$，证明 $P_t(i,j)=C_{ij}t^\ell+O(t^{\ell+1})$，并用最短路径跳率的乘积写出 $C_{ij}$。

</div>

<div data-mb-exercise="ch15-ex04">

**习题 15.4。** 若全部跳率乘同一常数 $c>0$，求 $\lambda,\alpha,\rho$ 的变化及热核的时间变换。用这一结果说明为什么图相同却可能有不同的混合时刻。

</div>

<div data-mb-exercise="ch15-ex05">

**习题 15.5。** 在对称两点图上令初始密度为 $(1+s,1-s)$，$0<s<1$。证明对 $t>0$，其熵严格小于 $e^{-4rt}H(s)$，但在 $s\downarrow0$ 时比值趋于一。解释这如何与锐常数 $\rho=4r$ 相容。

</div>

[本章习题解答](SOLUTIONS.md#第十五章)
