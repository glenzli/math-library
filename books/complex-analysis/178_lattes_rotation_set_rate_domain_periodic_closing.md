# 第一百七十八章 Lattès 旋转向量集与周期闭合

上一章证明向量轨道大偏差原理及压力梯度像的内部表示。本章利用 Lattès 扩张映射的计重逆像和统一轨道配对，确定速率函数的有限定义域恰为所有不变概率的观测平均形成的紧凸集，并给出全域有限的速率上界。随后利用环面周期格网建立定量轨道闭合及周期平均的凸逼近和稠密性。

## 178.1 不变概率的观测平均

保持第176–177章设定：$X=\mathbb P^1$ 带平坦商距离 $d_Q$，映射 $T=R_c$ 由复环面 $E=\mathbb C/\Lambda$ 的乘法 $[z]\mapsto[cz]$ 及符号商投影 $\pi$ 给出，其中 $c\Lambda\subset\Lambda$、$|c|>1$。为区别轨道长度，记映射度数 $D=|c|^2$、逆像收缩率 $\rho=|c|^{-1}$、空间直径 $D_Q$。取实向量 Lipschitz 观测 $f:X\to\mathbb R^d$、$\mu(f)=0$，定义

$$
S_n f(x)=\sum_{j=0}^{n-1}f(T^j x),\qquad A_n(x)=S_n f(x)/n.
$$

向量 Lipschitz 常数记为 $L_f$（Euclidean 范数），若每个分量分别 Lipschitz，取各常数平方和的平方根即可。令 $\mathcal M_T$ 表示 $T$-不变的 Borel 概率集合，定义旋转向量集

$$
\mathcal R_f=\left\{\int f\,d\nu:\nu\in\mathcal M_T\right\}.
$$

由紧度量空间上概率测度的弱紧性，$\mathcal M_T$ 为紧集：若 $\nu_k$ 弱趋于 $\nu$，对任意连续函数 $g$，因 $g\circ T$ 连续，可将关系 $\nu_k(g\circ T)=\nu_k(g)$ 传至极限。不变性为线性条件，所以该集合凸，且含原平衡概率 $\mu$，因而非空。映射取观测平均为连续仿射映射，故 $\mathcal R_f$ 是包含0的非空紧凸集。这里的旋转向量是观测平均，不要求动力系统 $T$ 具有旋转对称性。

对实参数 $t\in\mathbb R^d$，令

$$
M_n(t)=\max_{x\in X}\langle t,S_n f(x)\rangle,\qquad
\beta(t)=\max_{a\in\mathcal R_f}\langle t,a\rangle .
$$

由 $S_{n+m}=S_n+S_m\circ T^n$ 得 $M_{n+m}\le M_n+M_m$，故 Fekete 次可加引理给极限 $\lim M_n/n=\inf M_n/n$。对任意不变概率 $\nu$，其 $\nu(\langle t,f\rangle)$ 不超过 $M_n/n$。反过来，选取达到最大值的 $x_n$，考察经验概率 $\eta_n=n^{-1}\sum_{j=0}^{n-1}\delta_{T^j x_n}$，弱收敛子列的极限 $\eta$ 必不变，因为任意连续 $g$ 有

$$
|\eta_n(g\circ T)-\eta_n(g)|=\frac{|g(T^n x_n)-g(x_n)|}{n}
\le2\|g\|_\infty/n\to0.
$$

于是 $\eta(\langle t,f\rangle)=\lim M_n(t)/n$，恰达到最大不变平均。所以

$$
\boxed{\beta(t)=\lim_{n\to\infty}M_n(t)/n.}
$$

所得支撑函数可由有限轨道的最大平均值逼近。

## 178.2 计重逆像耦合与全局压力界

第167章的配对不仅控制最初逆像位置，还能统一控制对应的正向轨道。具体地对两个目标 $x,y$，取适当复平面提升 $\zeta,\eta$，使 $|\zeta-\eta|=d_Q(x,y)$。对 $\lambda\in\Lambda/(c^n\Lambda)$，配对逆像 $u=\pi[(\zeta+\lambda)/c^n]$、$v=\pi[(\eta+\lambda)/c^n]$。对 $0\le j<n$，

$$
d_Q(T^j u,T^j v)\le \rho^{n-j} d_Q(x,y),
$$

由复平面代表差乘 $c^j$ 后的长度得到。因此

$$
\|S_n f(u)-S_n f(v)\|
\le L_f D_Q\sum_{\ell=1}^n\rho^\ell
\le C_0,\qquad C_0=\frac{L_f D_Q\rho}{1-\rho}.
$$

此界独立于 $n$，且适用于分歧点的反演索引重合情形，因为配对按格商索引计数。

令 $\mathcal L_t g=P(e^{\langle t,f\rangle}g)$。对达到 $M_n(t)$ 的某个点 $u_*$，其终点 $T^n u_*$ 的计重逆像中包含 $u_*$。与任意目标 $y$ 的逆像配对，至少有一个 $v$ 使 $\langle t,S_n f(v)\rangle\ge M_n(t)-C_0\|t\|$。所有 $D^n$ 个逆像按重数等权，故

$$
D^{-n}e^{M_n(t)-C_0\|t\|}
\le\mathcal L_t^n1(y)\le e^{M_n(t)}.
$$

积分原平衡概率 $\mu$，用第176章 $Z_n(t)=\mu(\mathcal L_t^n1)$ 与压力极限 $\Lambda(t)=\lim n^{-1}\log Z_n(t)$，得

$$
\boxed{\beta(t)-\log D\le\Lambda(t)\le\beta(t)\qquad(t\in\mathbb R^d).}
$$

由于 $\Lambda$ 采用归一化逆像平均，估计中的 $D^{-n}$ 单索引权重给出常数项 $\log D$。上述证明利用所有计重逆像上的指数权和，不要求单条正向轨道具有正的初始测度。

这里压力估计中的最大值 $M_n(t)$ 可取到，因为 $S_n f$ 连续而空间紧致。次可加极限的证明中，经验概率的积分恰为 $M_n(t)/n$；沿任一弱收敛子列，该积分连续地传至极限，因此支撑函数恒等式成立而无需选择遍历概率。

## 178.3 有限速率域与旋转向量集

设 $I(a)=\sup_t(\langle t,a\rangle-\Lambda(t))$ 为第177章的速率函数。若 $a\in\mathcal R_f$，则 $\langle t,a\rangle\le\beta(t)$，并由第2节下界

$$
\langle t,a\rangle-\Lambda(t)\le\log D.
$$

取上确界得 $0\le I(a)\le\log D$（非负性用 $\Lambda(0)=0$）。若 $a\notin\mathcal R_f$，可由紧凸集严格分离找到 $t$ 使 $\langle t,a\rangle>\beta(t)$。例如令 $p$ 为该凸集到 $a$ 的最近点，$t=a-p$，投影变分不等式给 $t\cdot(b-p)\le0$ 对所有 $b\in\mathcal R_f$，于是 $t\cdot a-\beta(t)=\|a-p\|^2>0$。取参数 $q t$、$q>0$，第2节上界及支撑函数齐次性给

$$
\langle q t,a\rangle-\Lambda(q t)
\ge q(\langle t,a\rangle-\beta(t))\to+\infty .
$$

所以

$$
\boxed{\{a:I(a)<\infty\}=\mathcal R_f,\qquad 0\le I(a)\le\log D\quad(a\in\mathcal R_f).}
$$

因此本模型中速率函数的有限定义域确为闭紧凸集，且边界各点的速率有限。该结论只涉及有限上界与凸下半连续性，并不自动给出所有边界方向上的连续性或可微性。

若观测含退化方向 $\mathcal N$，则第176章这些方向的观测是连续余边界，其在任意不变概率下平均为零，故 $\mathcal R_f\subset\mathcal V=\mathcal N^\perp$。由第177章在有效空间中的压力梯度像结论（维数正时），可知 $\mathcal R_f$ 在 $\mathcal V$ 中相对内部非空，且梯度像为该相对内部。若 $\mathcal V=\{0\}$，旋转向量集便只是 $\{0\}$，其速率为0。上述有限定义域证明本身不要求压力 Hessian 非退化。

## 178.4 周期格网与定量闭合估计

设 $r_\Lambda$ 为格 $\Lambda$ 的 Euclidean 覆盖半径，即任意复数到某格点的距离不超过 $r_\Lambda$（例如基本平行四边形的最大半径给有限上界）。任取 $x=\pi[\zeta]$ 和整数 $n\ge1$，在格中选 $\lambda$ 满足 $|\lambda-(c^n-1)\zeta|\le r_\Lambda$。定义

$$
\zeta'=\frac{\lambda}{c^n-1},\qquad p=\pi[\zeta'] .
$$

因 $(c^n-1)\zeta'\in\Lambda$，环面提升满足 $[c^n\zeta']=[\zeta']$，所以 $T^np=p$；实际最小周期可为 $n$ 的因子。初始提升差有

$$
|\zeta-\zeta'|\le r_\Lambda/|c^n-1|
\le \frac{r_\Lambda\rho^n}{1-\rho}.
$$

后一个不等式用 $|c^n-1|\ge |c|^n-1$、$1-\rho^n\ge1-\rho$。于是整段轨道有距离界 $d_Q(T^j x,T^j p)\le r_\Lambda\rho^{n-j}/(1-\rho)$（$0\le j<n$）。将观测差求和，

$$
\boxed{\|A_n(x)-A_n(p)\|\le C_1/n,\qquad
C_1=L_f r_\Lambda\rho/(1-\rho)^2.}
$$

若 $T^n p=p$，则其经验概率为不变概率（即使最小周期更短），故 $A_n(p)\in\mathcal R_f$。由此，每个有限轨道平均到旋转集的距离不超过 $C_1/n$，得到定量的轨道逼近结论。

若保留尚未放宽的初始提升差，则令 $s=|c|$，由几何级数公式还可得较强的估计

$$
\|S_n f(x)-S_n f(p)\|\le L_f r_\Lambda\frac{\sum_{j=0}^{n-1}s^j}{|c^n-1|}
\le \frac{L_f r_\Lambda}{s-1}.
$$

所以闭合常数可取 $L_f r_\Lambda\rho/(1-\rho)$；此前记号 $C_1$ 的较宽界在后续使用时仍然有效。

## 178.5 周期旋转向量的凸逼近与稠密性

记 $\mathcal R_n^{\rm per}=\{A_n(p): T^np=p\}$，它是有限非空集；有限性由映射度数大于1、固定迭代非恒等得出，也可由两套环面周期格网直接看出。其凸包包含在 $\mathcal R_f$。对每个 $a=\nu(f)\in\mathcal R_f$，有 $a=\int A_n d\nu$，故对任意单位方向 $t$，$\langle t,a\rangle\le\max_x\langle t,A_n(x)\rangle$。第4节的闭合界进一步给 $\max_x\langle t,A_n(x)\rangle\le\max_{b\in\mathcal R_n^{\rm per}}\langle t,b\rangle+C_1/n$。利用前面相同的最近点分离论证，可知 $a$ 到 $\operatorname{conv}\mathcal R_n^{\rm per}$ 的距离至多 $C_1/n$。所以两者 Hausdorff 距离有

$$
d_H(\operatorname{conv}\mathcal R_n^{\rm per},\mathcal R_f)\le C_1/n .
$$

此外，不取凸包的周期旋转向量并集仍稠密于 $\mathcal R_f$。任取 $a\in\mathcal R_f$ 和 $\delta>0$，由第3节 $I(a)<\infty$，第177章的开集大偏差下界保证充分大的 $n$ 下，原平衡概率中的事件 $\|A_n-a\|<\delta/2$ 具有正概率（归一化对数下极限有限）。因此可选 $x_n$ 属于该事件。由第4节闭合，存在 $T^np_n=p_n$，且有 $\|A_n(p_n)-a\|<\delta/2+C_1/n<\delta$，其中最后一步在充分大 $n$ 时成立。故 $\bigcup_n\mathcal R_n^{\rm per}$ 稠密；更进一步，对每个固定旋转向量 $a$，所有充分大的轨道长度均可选相应周期点逼近。该实际周期逼近为定性结论；$C_1/n$ 是轨道闭合误差及凸包逼近界，并未给出不取凸包的 $\mathcal R_n^{\rm per}$ 对每个旋转向量的统一误差率。

由旋转集的紧致性，实际周期旋转向量集本身还具有不带明确速率的 Hausdorff 收敛：给定 $\delta>0$，在旋转集内选有限 $\delta/2$-网。对每个网点用前述定性结论找到一个长度阈值，使所有超过阈值的长度均存在相距小于 $\delta/2$ 的周期旋转向量。取这些有限阈值的最大值，再由三角不等式及 $\mathcal R_n^{\rm per}\subset\mathcal R_f$ 得 $d_H(\mathcal R_n^{\rm per},\mathcal R_f)\to0$。这里仍没有声称其收敛速度为 $O(n^{-1})$。

![图178-1](figures/178_convex_hull_vs_point_set.svg)

图178-1　区分有限点集与其凸包的逼近误差。作为纯凸几何示例，设 $\mathcal R$ 为单位闭圆盘，$E=\{e^{ij\pi/3}:0\le j<6\}$ 为正六边形顶点。边界点 $a=e^{i\pi/6}$ 在凸包上的最近点是相邻两个顶点的中点 $q=(1+e^{i\pi/3})/2$，故 $d(a,\operatorname{conv}E)=1-\sqrt3/2$；其最近的离散点则为相邻顶点，故 $d(a,E)=\sqrt{2-\sqrt3}$。图形按相同坐标比例绘制，两种距离并不相同。这只是说明凸包逼近界不能直接当作离散点集的逼近界，并非断言图中的集合恰是某个 Lattès 观测的旋转向量集。

## 习题

<div data-mb-exercise="ch178-ex01">

证明不变概率观测平均集紧凸、非空，并由有限轨道最大和的次可加性和经验概率证明其支撑函数极限。

</div>

<div data-mb-exercise="ch178-ex02">

从第167章计重逆像配对推导全过程观测和的统一误差，继而证明 $\beta(t)-\log D\le\Lambda(t)\le\beta(t)$。

</div>

<div data-mb-exercise="ch178-ex03">

证明有限速率定义域恰等于旋转向量集，且其中所有速率值不超过 $\log D$。说明有固有退化方向时的有效空间关系。

</div>

<div data-mb-exercise="ch178-ex04">

从格覆盖半径出发构造闭合点 $T^np=p$，并证明任意有限轨道平均到其周期旋转向量的 $O(n^{-1})$ 界。

</div>

<div data-mb-exercise="ch178-ex05">

证明固定长度周期旋转向量的凸包以 $O(n^{-1})$ 的 Hausdorff 距离逼近旋转集，并结合开集大偏差证明实际周期旋转向量的稠密性。区分两种速度结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十八章)
