# 第五章　平衡涨落与零频响应的缺项

上章看到，封闭系统受迫后可以一直带着振荡。若把外场开得极慢，测到的响应，是否就是在新外场下重新取一次 Gibbs 平均值？一个最短的反例是外场只改变已经对角的能量：在同一温度下重新取平衡，概率会改；只让系统酉演化，概率却纹丝不动。这不是频率算得不够低。本章把差异精确放到等能级块里，再说明为什么有限频率的涨落与吸收相互决定，而零频上的静态涨落可能完全没有吸收对应物。

## 5.1　两个零频问题，两个制备方式

保留上章的 $H,\rho,\beta$，令 $\langle X\rangle=\operatorname{Tr}(\rho X)$，$X^\circ=X-\langle X\rangle I$。对固定的测量 $A=A^*$ 和外场方向 $B=B^*$，定义等温平衡响应及因果核的零频响应：

$$
\begin{aligned}
\chi^{\mathrm{eq}}_{AB}
&=\left.\frac{d}{dh}\operatorname{Tr}\!\left(
A\,\frac{e^{-\beta(H-hB)}}{\operatorname{Tr}e^{-\beta(H-hB)}}\right)\right|_{h=0},\\
\chi^{\mathrm{dyn}}_{AB}
&=\lim_{\eta\downarrow0}\chi_{AB}(\mathrm{i}\eta).
\end{aligned}
\tag{5.1}
$$

第一式是在同一个温度下对各个外场重新取平衡；第二式使用同一个初始 $\rho$，用很慢的指数开场读出线性系数。例如在观察时刻 $0$ 之前令 $f(s)=e^{\eta s}$，先从有限早时刻 $-T$ 的平衡态开始，因果公式给出 $\int_0^T e^{-\eta u}K_{AB}(u)\,du$。固定 $\eta>0$ 再令 $T\to\infty$，便得到第二式中的 $\chi_{AB}(\mathrm{i}\eta)$。这里一直在讨论**先取线性导数**再延长开场时间，并不假定有限强度的演化会自动热化。

用 $\Pi_E$ 记 $H$ 的特征值 $E$ 对应的正交投影，和式对**互异**的能量 $E$ 取。记

$$
\mathcal P_H(X)=\sum_E\Pi_E X\Pi_E,\qquad
A_\parallel=\mathcal P_H(A^\circ),\qquad B_\parallel=\mathcal P_H(B^\circ).
\tag{5.2}
$$

这一步删去跨能级的矩阵块，保留同能级块的全部条目。如果能级有重数，“保留各个对角元”的说法就依赖于基；(5.2) 不依赖于基。

**定理 5.1（等温响应与零频响应的差）。** 在上述有限维条件下，$\chi^{\mathrm{dyn}}_{AB}$ 存在，且

$$
\chi^{\mathrm{eq}}_{AB}-\chi^{\mathrm{dyn}}_{AB}
=\beta\operatorname{Tr}(\rho A_\parallel B_\parallel).
\tag{5.3}
$$

特别地，$\chi^{\mathrm{dyn}}_{BB}\ge0$，而 $\chi^{\mathrm{eq}}_{BB}\ge\chi^{\mathrm{dyn}}_{BB}$。两种自响应相等当且仅当 $\mathcal P_H(B)=\langle B\rangle I$，不要求每个等能级空间都是一维的。对两个不同的矩阵 $A,B$，差值不必非负。

**证明。** 将 $-\beta H$ 和方向 $\beta B$ 代入第二章的式 (2.2)，得
$\chi^{\mathrm{eq}}_{AB}=\beta\operatorname{Tr}(A^\circ\Omega_\rho(B^\circ))$。
在 $H$ 的标准正交特征基内，用式 (2.4) 的对数平均 $\ell$ 写出

$$
\chi^{\mathrm{eq}}_{AB}=\beta\sum_{j,k}\ell(p_j,p_k)A^\circ_{jk}B^\circ_{kj}.
\tag{5.4}
$$

对 $\Delta_{jk}\ne0$，有 $\log p_j-\log p_k=\beta\Delta_{jk}$，所以 $\beta\ell(p_j,p_k)=(p_j-p_k)/\Delta_{jk}$，中心化也不改变这些条目。于是 (5.4) 中跨能级的部分恰好等于 (4.6) 令 $z=\mathrm{i}\eta\to0$ 的极限。积分变换的有限和里没有 $\Delta_{jk}=0$ 的项，这个极限无需主值。原先 (5.4) 里同能级的部分仍在，且 $\ell(p_j,p_k)=p_j$，正好是式 (5.3)。自响应时，跨能级系数均非负，同能级差项为 $\beta\operatorname{Tr}(\rho B_\parallel^2)\ge0$。$\rho$ 正定，后者为零当且仅当 $B_\parallel=0$。证毕。

**例题 5.2（无动力响应的热涨落）。** 取 $B=A=H$。系统在 $H-hH$ 下的各个能量被同一个因子缩放，旧状态却仍与 Hamiltonian 交换。故 $\chi^{\mathrm{dyn}}_{HH}=0$。从 (5.3) 得 $\chi^{\mathrm{eq}}_{HH}=\beta(\langle H^2\rangle-\langle H\rangle^2)$。只要 $H$ 不为标量矩阵，后者严格为正。

## 5.2　把缺项读成不会被时间平均洗掉的部分

记 Kubo–Mori 时间配对为
$C_{AB}^{\mathrm{KM}}(u)=\operatorname{Tr}(A^\circ(u)\Omega_\rho(B^\circ))$。
将式 (5.4) 的各项乘以 $e^{-\mathrm{i}\Delta_{jk}u}$ 并去掉前面的 $\beta$，就是这个配对。它有两条直接可验的性质：

$$
-\beta\frac{d}{du}C_{AB}^{\mathrm{KM}}(u)=K_{AB}(u)\quad(u>0),\qquad
\lim_{T\to\infty}\frac1T\int_0^T C_{AB}^{\mathrm{KM}}(u)\,du
=\operatorname{Tr}(\rho A_\parallel B_\parallel).
\tag{5.5}
$$

第一条逐项微分，利用 $\beta\Delta_{jk}\ell(p_j,p_k)=p_j-p_k$；第二条逐项平均，$\Delta_{jk}\ne0$ 的指数项平均为 $(1-e^{-\mathrm{i}\Delta_{jk}T})/(\mathrm{i}\Delta_{jk}T)$，趋于零。$\Delta_{jk}=0$ 的项本就是常数。对 (4.5) 分部积分也得到同一条分界：

$$
\chi_{AB}(\mathrm{i}\eta)
=\beta C_{AB}^{\mathrm{KM}}(0)
-\beta\eta\int_0^\infty e^{-\eta u}C_{AB}^{\mathrm{KM}}(u)\,du .
\tag{5.6}
$$

该积分的每个非恒定振荡项乘了 $\eta/(\eta+\mathrm{i}\Delta_{jk})$，趋于零，常数项乘一。这从时间域再证明了 (5.3)。重点是，这里做了时间平均或指数加权平均；一般不能用 $C_{AB}^{\mathrm{KM}}(u)$ 本身的长时间点态极限来代替它。

## 5.3　详细平衡和涨落耗散关系

现在只测、只驱动同一个自伴 $B$。用 $B^\circ$ 定义一个有限正测度

$$
S_B=\sum_{j,k}p_j|B^\circ_{jk}|^2\,\delta_{\Delta_{jk}} .
\tag{5.7}
$$

这里 $\delta_d$ 是位于 $d$ 的单位点质量，谱测度按配对本身归一化，没有另乘 $2\pi$。直接展开迹可知 $\operatorname{Tr}(\rho B^\circ(u)B^\circ)=\int e^{-\mathrm{i}\omega u}\,S_B(d\omega)$，所以测度的总质量是平衡方差 $\langle (B^\circ)^2\rangle$。定义镜像 $\check S_B(D)=S_B(-D)$，其中 $D$ 是 Borel 集合，$-D=\{-\omega:\omega\in D\}$。交换 $j,k$ 后，用 $p_k=e^{-\beta\Delta_{jk}}p_j$ 可得

$$
\check S_B(d\omega)=e^{-\beta\omega}S_B(d\omega).
\tag{5.8}
$$

这就是有限 Gibbs 态在频域的**详细平衡**：同一跃迁，反向与正向的谱权比是 Gibbs 权重之比。等式是测度上的等式，即右边按给定正函数逐个乘上各点质量。

令 $D_B$ 为 (4.8) 中的有符号吸收谱测度，即 $\operatorname{Im}\chi_{BB}(\omega+\mathrm{i}\eta)\,d\omega$ 的弱极限。其正频点质量为 $\pi(p_j-p_k)|B_{jk}|^2$ 按能级差汇总，负频项符号相反。从 (5.8) 立即得到

$$
\begin{aligned}
D_B(d\omega)
&=\pi\bigl(1-e^{-\beta\omega}\bigr)S_B(d\omega)\\
&=2\pi\tanh(\beta\omega/2)\,S_B^{\mathrm{sym}}(d\omega),
\qquad S_B^{\mathrm{sym}}=\tfrac12(S_B+\check S_B).
\end{aligned}
\tag{5.9}
$$

第二行只是把第一行与 $(1+e^{-\beta\omega})S_B=2S_B^{\mathrm{sym}}$ 合起来。这是本书变换约定下的有限维涨落耗散关系。它将所有**非零频率**上的配对与吸收一一对应；但 $\tanh(\beta\omega/2)$ 在零点为零，吸收谱不记录 $S_B(\{0\})$。这个零频质量就是 $\operatorname{Tr}(\rho B_\parallel^2)$，正是 (5.3) 自响应的缺项除以 $\beta$。相应地，从非零的正频吸收可取回

$$
\chi^{\mathrm{dyn}}_{BB}=\frac{2}{\pi}
\int_{(0,\infty)}\frac{1}{\omega}\,D_B(d\omega),
\tag{5.10}
$$

因为谱线 $\omega=d$ 的重量为 $\pi g_d$，而 (4.6) 在零处给出 $2\sum_{d>0}g_d/d$。固定有限系统有正的最小非零能级差（或根本无非零谱线），故此积分良定义；没有在零频点对 $D_B$ 作除法。

## 5.4　能隙缩小时，不要调换两个极限

**例题 5.3（一道谱线掉进零频）。** 设 $H_g=\operatorname{diag}(0,g)$，$g>0$，$B=\begin{pmatrix}0&1\\1&0\end{pmatrix}$。此时 $B_\parallel=0$，由 (4.6) 得

$$
\chi_{BB,g}(\mathrm{i}\eta)
=\frac{2g\tanh(\beta g/2)}{g^2+\eta^2}.
\tag{5.11}
$$

先令 $\eta\downarrow0$ 再令 $g\downarrow0$，得到 $\beta$。先把频率分辨率固定（$\eta>0$）再令 $g\downarrow0$，先得到零，随后令 $\eta\downarrow0$ 仍为零。直接取 $g=0$ 时，两个能级并成一个等能级块，$B$ 整体成为保留块，$\chi^{\mathrm{dyn}}_{BB}=0$，而 $\chi^{\mathrm{eq}}_{BB}=\beta$。这不是等温导数忽然有了跳变，而是能级差趋零时，动力学读取零频的极限并不一致。

这里再看一眼 (5.9) 就能分开两种现象：吸收的两条谱线权重 $\pm\pi\tanh(\beta g/2)$ 都趋于零，但涨落的点质量移到了零频，总方差始终为一。这些吸收测度弱收敛到零，不能从它们的极限恢复静态热涨落。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（只改变能级的相对热权重）。** 令 $H=\operatorname{diag}(0,\Delta)$、$\Delta>0$，$B=\operatorname{diag}(1,-1)+bI$，$b$ 为实数。求 $S_B$、$\chi^{\mathrm{dyn}}_{BB}$ 与 $\chi^{\mathrm{eq}}_{BB}$。另从受外场后的两态 Gibbs 概率直接微分，核对等温响应不依赖于 $b$。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（重能级内，非对角元也是零频）。** 取 $H=\operatorname{diag}(0,0,\Delta)$，$\Delta>0$，且
$$
B=\begin{pmatrix}0&u&0\\u&0&v\\0&v&0\end{pmatrix}
$$
其中 $u,v$ 实。求 $S_B(\{0\})$、$\chi^{\mathrm{dyn}}_{BB}$ 及两种自响应的差。若把零能级内的基换成原来的两个基向量的归一化和、差，这些量会改吗？

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（交叉响应的差不必正）。** 令 $H=\operatorname{diag}(0,\Delta)$、$\Delta>0$，以 $X,Y$ 为练习 4.2 的两矩阵，令 $Z=\operatorname{diag}(1,-1)$。测量 $A=X+aZ$，驱动 $B=Y+bZ$，其中 $a,b$ 为实数。求 $\chi_{AB}(\mathrm{i}\eta)$、$\chi^{\mathrm{dyn}}_{AB}$、$\chi^{\mathrm{eq}}_{AB}$，举出等温减动力差为负的参数。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（两条谱线的详细平衡）。** 取 $H=\operatorname{diag}(0,\Delta,3\Delta)$、$\beta\Delta=\log 2$，编号 $0,1,2$，令 $B_{01}=1,\ B_{02}=2$，下三角元取共轭，其余元取零。算出 $S_B$ 和 $D_B$，再从吸收谱正频部分算出 $\chi^{\mathrm{dyn}}_{BB}$；与等温自响应相等吗？

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（按不同速度把两种尺度一起缩小）。** 在例题 5.3 中令 $g\downarrow0$，$\eta>0$ 同时趋于零，并使 $\eta/g\to r\in[0,+\infty]$。求 $\chi_{BB,g}(\mathrm{i}\eta)$ 的极限，包括 $r=0$ 和 $r=+\infty$。由这些联合极限，解释为什么不能说这两个参数趋零时存在唯一的响应值。

</div>
