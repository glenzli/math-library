# 第三十四章　清空后反复休假，等待为什么多一个余寿

服务台清空后若立刻去做例行维护，下一件工单不一定能立刻开始。只把维护长度加到工作量里还不够：随机到达往往撞到较长的一段维护，而且只需要等它剩下的那一截。本章考察每次清空后反复休假、回来仍没工单就再休一次的服务台。通过计算一个完整周期的工作量占用，得到一条精确分解：普通排队的等待，再加一份按平稳时钟观察到的休假余寿。

## 34.1　把剩余休假换算成眼前还欠的时间

到达为速率 $\lambda>0$ 的 Poisson 流；工单服务时间 $B>0$ 独立同分布，与到达流独立，设 $\rho=\lambda\mathbb EB<1$。单台按到达顺序服务。每当系统清空，立即独立抽一次休假长度 $S>0$，假定 $0<\mathbb ES<\infty$。休假期间不服务，结束后若有工单就持续服务直至再次清空；否则立刻再休一次。所有休假彼此独立，并和到达、工时独立。

记 $V(t)$ 为时刻 $t$ 到达一件假想工单要等待的时间，即尚未处理的总工时加当前剩余休假。每次休假开始时 $V$ 跳到新抽的 $S$；之后在正值区间以速率一下降，每次到达加一个工时 $B$，直到首次回到零。这也涵盖休假内完全没有到达的情况：此时刚回到零、就启动下一次休假。休假到结束之前，剩余休假始终为正，故不会中途误判为清空。我们用从一次休假启动到下一次启动的时间作再生周期，并在周期终止处记下一次重置前的 $V=0$。

先处理通用的正值段：从独立的初始余额 $L>0$ 出发，过程 $L+\sum_{T_i\le t}B_i-t$ 首次降到零的时间记为 $\tau_L$。这里只考察其到达零以前的路径。因为输入的长期工时率为 $\rho<1$，强大数律给 $\tau_L<\infty$ 几乎处处。下降是连续的，首次到零不带负的下穿量。若 $\mathbb EL<\infty$，对有界停时 $\tau_L\wedge t$ 用复合 Poisson 工作量的补偿公式，
$$
\mathbb E V(\tau_L\wedge t)=\mathbb EL-(1-\rho)\mathbb E(\tau_L\wedge t)\ge0.
$$
因而 $\mathbb E\tau_L\le\mathbb EL/(1-\rho)$。再令 $t\uparrow\infty$，到达工时和与停时都可用单调收敛，终点身份 $0=L+\sum_{T_i\le\tau_L}B_i-\tau_L$ 给
$$
\mathbb E\tau_L=\frac{\mathbb EL}{1-\rho}.
\tag{34.1}
$$
这比只使用强大数律更强：它给再生占用公式需要的有限平均周期。

## 34.2　一个周期把两个变换乘到一起

记 $\beta(s)=\mathbb Ee^{-sB}$、$\nu(s)=\mathbb Ee^{-sS}$、$\kappa(s)=s-\lambda(1-\beta(s))$。因为 $1-e^{-sB}\le sB$，对 $s>0$ 有 $\kappa(s)\ge(1-\rho)s>0$。

**引理 34.1（正值段占用变换）。** 若初始 $L$ 独立于之后的输入且可积，则
$$
\mathbb E\int_0^{\tau_L} e^{-sV(t)}\,dt=\frac{1-\mathbb E e^{-sL}}{\kappa(s)},\qquad s>0.
\tag{34.2}
$$

**证明。** 在两次到达间 $V$ 以速率一下降，故 $e^{-sV}$ 对时间的导数是 $s e^{-sV}$。到达时则在函数值上加 $e^{-sV(t-)}(e^{-sB}-1)$。对到达增量用 Poisson 补偿公式取期望，得到系数 $\lambda(\beta(s)-1)$ 乘同一占用积分。漂移和跳差都可在 $\tau_L$ 前积分，因为 (34.1) 给有限段均值，函数和每次跳差有界。终值减初值的期望为 $1-\mathbb E e^{-sL}$，合并两种贡献即得 (34.2)。

**定理 34.2（反复休假的稳态等待分解）。** 令 $W_0$ 为相同到达和服务条件、没有休假的平稳等待；令 $R$ 满足
$$
\mathbb P(R>r)=\frac{\mathbb E(S-r)_+}{\mathbb ES},\qquad r\ge0.
$$
反复休假的平稳等待 $W_{\mathrm{rep}}$ 与独立两项的和 $W_0+R$ 同分布。

**证明。** 再生周期的始值为 $L=S$，平均周期由 (34.1) 给出。由再生占用公式、(34.2)，随机时刻的虚拟等待的 Laplace 变换为
$$
\frac{(1-\rho)s}{\kappa(s)}\ \cdot\ \frac{1-\nu(s)}{s\mathbb ES}.
\tag{34.3}
$$
Poisson 到达所见稳态等于时间稳态（PASTA），且其实际等待是到达前的虚拟等待。第一个因子是[普通 M/G/1](07_mg1_waiting_laplace_transform.md)的等待变换。第二个是以密度 $\mathbb P(S>r)/\mathbb ES$ 放在 $r\ge0$ 的分布变换，经 Tonelli 积分即为上面的 $R$。两个因子相乘等于独立和的变换，利用非负变量变换的唯一性得分解。独立的是构造这份分布时的两项，不要求现实排队录像里可把等待逐条切成两个相互独立的时间段。

这里计算的是平稳时间占用；没有假定从某个固定时刻启动后单时点分布一定收敛。平均额外等待为 $\mathbb ER=\mathbb ES^2/(2\mathbb ES)$。普通等待的均值为 $\lambda\mathbb EB^2/[2(1-\rho)]$；在二阶矩无穷时也可取扩展值，从普通变换的零点极限得到这一公式：$[s\mathbb EB-(1-\beta(s))]/s^2=\mathbb E\int_0^B(1-e^{-su})/s\,du\uparrow\mathbb EB^2/2$ 当 $s\downarrow0$。所以有平稳等待不等于有有限的平均等待。[下一章](35_single_vacation_idle_atom_and_waiting_decomposition.md)只让服务台清空后休一次，并把休完之后可能真正空闲的时间加回分母。

## 习题

<div data-mb-exercise="ch34-ex01">

休假时长恒为 $a>0$。求稳态额外等待的分布和均值，解释为什么不恒等于 $a$。

</div>

<div data-mb-exercise="ch34-ex02">

若 $S$ 是速率 $\theta$ 的指数变量，求 (34.3) 的第二个因子和对应的均值。

</div>

<div data-mb-exercise="ch34-ex03">

若 $\mathbb P(S>x)=x^{-3/2}$ 对 $x\ge1$ 成立，且 $S\ge1$，求平均再生周期是否有限，并判断额外等待的平均是否有限。

</div>

<div data-mb-exercise="ch34-ex04">

取工时恒为二、$\lambda=0.4$、休假时长恒为三。求平稳平均等待。它是否包含新到工单自己的服务时间？

</div>

<div data-mb-exercise="ch34-ex05">

用周期占用计算长期中服务台正在休假的时间比例。为什么虚拟工作量几乎处处为正，却不能据此说服务台一直在服务？

</div>

## 延伸阅读

[Fuhrmann 与 Cooper，《Stochastic Decompositions in the M/G/1 Queue with Generalized Vacations》](https://doi.org/10.1287/opre.33.5.1117) 讨论一般休假下的队列分解。本章特化到连续时间虚拟等待，以代价可直接核对的再生正值段导出公式。
