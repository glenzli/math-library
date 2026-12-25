# 第五十九章　随机挑一个繁忙时刻，看到的忙期为什么长得多

从空队列进入忙期时，常常只用服务少数业务就能重新清空。若把观察时刻扔到一条很长的运行记录里，再要求它恰好落在忙期，长忙期天然占着更多时钟刻度，更容易被抽到。负荷逼近一时，这两种抽法甚至不是同一个时间尺度：从开头抽的忙期仍有临界分布极限，从时钟里抽到的整段长度却按平方尺度变大。

## 59.1　条件于繁忙，从长时间轴抽样会给忙期长度加权

设 $0<\lambda<\mu$，空时等待 $I$ 为率 $\lambda$ 的指数，随后进入忙期 $B$，回到零再重复。各周期独立同分布，且空等待与下一个忙期独立。令 $\varepsilon=\mu-\lambda$。[上一章](58_mm1_busy_period_catalan_paths_and_bessel_tail.md)的变换在零点求导给 $\mathbb EB=1/\varepsilon$，所以一个周期的平均长度有限，设备长期繁忙比例为 $\mathbb EB/(\mathbb EI+\mathbb EB)=\lambda/\mu$。

在平稳的时间观察中条件于当前忙，记所处整段忙期长度为 $\widetilde B$、当前年龄为 $A$、剩余时间为 $D$。由再生报酬公式，对任意有界非负的 $g$，

$$
\mathbb E[g(\widetilde B,A,D)\mid\text{繁忙}]
=\frac{1}{\mathbb EB}\mathbb E\int_0^B g(B,s,B-s)\,ds.
$$

分子是恰落在这段区间时累积的时间权重；分母是每周期繁忙时间。可等价地先抽长度偏置律 $\Pr(\widetilde B\in db)=b\,\Pr(B\in db)/\mathbb EB$，再用独立的 $U\sim\operatorname{Unif}(0,1)$ 设 $A=U\widetilde B,\ D=(1-U)\widetilde B$。下文写这些变量的分布时始终指这个繁忙条件律。

## 59.2　长度偏置的变换可以从普通忙期求导

写 $\phi_\lambda(s)=\mathbb E e^{-sB}$。由 $\mathbb EB<\infty$ 可对非负 $s$ 下的指数积分求导；再对忙期二次方程求导，得

$$
\mathbb E e^{-s\widetilde B}
=-\frac{\phi_\lambda'(s)}{\mathbb EB}
=\frac{\varepsilon\phi_\lambda(s)}
       {\sqrt{(\lambda+\mu+s)^2-4\lambda\mu}}.
$$

末式在 $s=0$ 等于一。普通忙期的变换 $\phi_\lambda$ 与观察忙期的变换相差的不只是平移或某个固定比例；求导对应每段长度本身的加权，这一步若略去，会误认系统快要满负荷时究竟什么量变长。

## 59.3　重交通下，一个长度有临界极限，另一个有 Gamma 极限

令 $\mu$ 固定、$\lambda\uparrow\mu$。普通忙期 $B$ 的 Laplace 变换逐点趋于临界 $\lambda=\mu$ 的变换，故 $B$ 依分布趋于临界忙期；该临界律几乎处处有限、却无有限均值，因此不妨碍 $1/\varepsilon$ 发散。写

$$
\gamma=(\sqrt\mu-\sqrt\lambda)^2
=\frac{\varepsilon^2}{(\sqrt\mu+\sqrt\lambda)^2}.
$$

由于 $\mathbb E(\gamma B)=\gamma/\varepsilon\to0$，在平方尺度上，普通忙期反而依概率趋零。对长度偏置的忙期，将上式的变换取 $s=\gamma u$。有

$$
(\lambda+\mu+\gamma u)^2-4\lambda\mu
=\gamma(1+u)\,[4\sqrt{\lambda\mu}+\gamma(1+u)],\qquad
\varepsilon^2=\gamma(4\sqrt{\lambda\mu}+\gamma).
$$

且 $1-\phi_\lambda(\gamma u)\le \gamma u/\varepsilon\to0$，故

$$
\mathbb E e^{-u\gamma\widetilde B}\longrightarrow (1+u)^{-1/2},
\qquad
\gamma\widetilde B\ \Longrightarrow\ G,\quad G\sim\operatorname{Gamma}(1/2,1)
$$

（第二个参数是率）。给定长度的均匀切分在极限中保留，于是 $(\gamma A,\gamma D)\Longrightarrow(UG,(1-U)G)$。年龄和余量具有相同边缘，但共享一段随机长度，通常不是独立的。

## 59.4　普通抽法很少遇到一段平方尺度的忙期

固定 $a>0$。在 $t\ge a/\gamma$ 的范围，上一章的 Bessel 渐近可以一致使用：其自变量 $2\sqrt{\lambda\mu}\,t$ 的最小值趋于无穷，而一元函数的渐近相对误差在充分大的自变量上一致小。换元 $t=z/\gamma$ 后有

$$
\lim_{\lambda\uparrow\mu}\frac{\Pr(\gamma B>a)}{\sqrt\gamma}
=\frac{1}{2\sqrt{\pi\mu}}\int_a^\infty z^{-3/2}e^{-z}\,dz.
$$

这里的极限不是普通忙期在平方尺度上的概率分布，而是罕见长时段的概率首项。它与长度偏置的非退化极限兼容：这样的段数量少，却在时间长度里占高权重。要回答“进入系统后这段忙期多久结束”与“我走进一台正在忙的系统，当前忙期还有多久”，先要说明抽样的是哪一种时钟。

## 习题

<div data-mb-exercise="ch59-ex01">

取 $\mu=1,\lambda=0.81$。求 $\gamma$、繁忙比例与普通忙期均值。再用变换的二阶导数求 $\mathbb E\widetilde B$，以数值比较二者。

</div>

<div data-mb-exercise="ch59-ex02">

若 $G\sim\operatorname{Gamma}(1/2,1)$、$U$ 独立均匀，求 $(UG,(1-U)G)$ 的两个边缘均值及其协方差。这里只要求极限律的矩，不预先假定缩放变量各矩都收敛。

</div>

<div data-mb-exercise="ch59-ex03">

求取样忙期余量的缩放极限 $(1-U)G$ 的 Laplace 变换与联合年龄、余量的密度。为什么两个边缘同分布并不推出联合独立？

</div>

<div data-mb-exercise="ch59-ex04">

固定 $a>0$。用第 59.4 节给出普通忙期超过 $a/\gamma$ 的概率相对于 $\varepsilon$ 的极限比值，并比较按时间取样的忙期在同一门槛的极限概率。

</div>

<div data-mb-exercise="ch59-ex05">

若直接设 $\lambda=\mu$，为什么不能仍然用 $b\,\Pr(B\in db)/\mathbb EB$ 给出一个忙期长度分布？同时说明普通忙期在临界点是否仍为有限随机变量。

</div>
