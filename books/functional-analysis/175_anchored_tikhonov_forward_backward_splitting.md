# 第一百七十五章 锚定 Tikhonov 前向后向分裂的移动零点选择

第173–174章建立了极大单调算子静态正则化路径的强收敛性及动态近端跟踪定理。本章研究多值极大单调算子与单值余强单调算子之和的零点问题。将锚定正则项置于隐式步骤中、将单值算子置于显式前向步骤中，可利用前向映射的非扩张性及强单调预解的收缩性，建立动态零点选择及误差估计。

## 175.1 和算子的极大单调性和静态锚点

令 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 极大单调，$B:H\to H$ 为 $\beta$-余强单调映射，$\beta>0$，即

$$
\langle Bx-By,x-y\rangle\ge\beta\|Bx-By\|^2.
$$

此条件蕴含单调性；由 Cauchy–Schwarz，若 $Bx\ne By$，则 $\beta\|Bx-By\|^2\le\|Bx-By\|\|x-y\|$，除以 $\|Bx-By\|$ 得 $\beta^{-1}$-Lipschitz 性，零差情形直接成立。更一般地，设 $B$ 单调且全空间 Lipschitz，常数为 $L_B<\infty$，则 $M=A+B$ 单调（对任意两个图点，分别应用两个算子的单调性）。取 $\lambda>0$ 使 $\lambda L_B<1$，常映射的情形也可任取正 $\lambda$。对任意 $v\in H$，包含式 $v\in x+\lambda Mx$ 等价于 $x=J_{\lambda A}(v-\lambda Bx)$；右端将完整 Hilbert 空间映入自身，且 Lipschitz 常数至多 $\lambda L_B<1$。由 Banach 不动点定理存在唯一解。因此 $I+\lambda M$ 满射，结合 $M$ 的单调性及 Minty 定理，知 $M$ 极大单调。此证明不需要 $B$ 具有余强单调性，因而亦适用于下一章。

假设 $Z=\{x:0\in A x+B x\}$ 非空，固定锚点 $a\in H$，令 $z_*=P_Za$、$D=\|z_*-a\|$。由第173章对 $M$ 的结论，对每个 $\varepsilon>0$，静态正则化路径点 $z_\varepsilon$ 由

$$
0\in A z_\varepsilon+Bz_\varepsilon+\varepsilon(z_\varepsilon-a)
$$

唯一确定，且 $z_\varepsilon\to z_*$ 强收敛；路径满足参数相对变化量的估计

$$
\|z_\varepsilon-z_\delta\|\le
D\frac{|\varepsilon-\delta|}{\max(\varepsilon,\delta)} .
$$

不要求 $Z$ 为单点，也不要求 $A$ 是次微分算子。

## 175.2 一次前向后向步及其线性收缩

给定步长 $0<\tau\le2\beta$，对固定 $\varepsilon>0$ 考虑以下带隐式正则项的前向后向包含式

$$
0\in A y+B x+\varepsilon(y-a)+(y-x)/\tau .
$$

求解该方程只需计算 $Bx$，并应用 $A$ 的预解：

$$
T_{\tau,\varepsilon}x=
J_{\frac{\tau}{1+\tau\varepsilon}A}
\left(\frac{x-\tau Bx+\tau\varepsilon a}{1+\tau\varepsilon}\right).
$$

由余强单调性，

$$
\|(x-\tau Bx)-(y-\tau By)\|^2
\le\|x-y\|^2-\tau(2\beta-\tau)\|Bx-By\|^2
\le\|x-y\|^2.
$$

故前向映射在该步长范围内非扩张。进一步应用预解非扩张和输入缩放，得到

$$
\boxed{\|T_{\tau,\varepsilon}x-T_{\tau,\varepsilon}y\|
\le q\|x-y\|,\qquad q=(1+\tau\varepsilon)^{-1}<1.}
$$

令 $y=x=z_\varepsilon$，隐式包含式即为静态正则化方程，故 $T_{\tau,\varepsilon}z_\varepsilon=z_\varepsilon$，由收缩性知它为唯一不动点。固定 $\varepsilon$ 反复应用映射，有 $\|T_{\tau,\varepsilon}^kx-z_\varepsilon\|\le q^k\|x-z_\varepsilon\|$。这里允许端点步长 $\tau=2\beta$：此时前向映射一般只非扩张，但隐式正则化仍提供严格收缩。例如取 $A=0,B=\beta^{-1}I,a=0$，端点步长下 $T_{2\beta,\varepsilon}x=-x/(1+2\beta\varepsilon)$，恰达到所给收缩常数。若 $\tau>2\beta$，同一例的倍率为 $(\tau/\beta-1)/(1+\tau\varepsilon)$，对 $0<\varepsilon<1/\beta-2/\tau$ 大于1。因此所给步长范围不能不依赖正则强度而普遍扩大。

## 175.3 不精确后向求解的残差尺度

非精确求解时，设实际候选点为 $x_{k+1}$ 与某个 $w_{k+1}\in A x_{k+1}$。定义图方程残差

$$
r_k=w_{k+1}+Bx_k+\varepsilon_k(x_{k+1}-a)
+(x_{k+1}-x_k)/\tau_k,\qquad \|r_k\|\le\rho_k .
$$

令 $y=T_{\tau_k,\varepsilon_k}x_k$ 为精确步，取 $w_y\in Ay$ 使精确方程成立。两个包含式对应的等式相减，显式项 $Bx_k$ 恰好抵消，

$$
r_k=w_{k+1}-w_y+(\varepsilon_k+1/\tau_k)(x_{k+1}-y).
$$

与位移 $x_{k+1}-y$ 取内积，利用 $A$ 的单调性及 Cauchy–Schwarz，得到

$$
\boxed{\|x_{k+1}-T_{\tau_k,\varepsilon_k}x_k\|
\le \tau_k q_k \rho_k,\quad q_k=(1+\tau_k\varepsilon_k)^{-1}.}
$$

该估计与第174章整体隐式近端步的残差界相同，但仅需给出 $A$ 的真实图元素。若数值程序使用近似前向值 $\widetilde B_k$，并实际控制的是 $\widetilde r_k=w_{k+1}+\widetilde B_k+\varepsilon_k(x_{k+1}-a)+(x_{k+1}-x_k)/\tau_k$，则原问题残差满足 $r_k=\widetilde r_k+(Bx_k-\widetilde B_k)$。若已知 $\|\widetilde r_k\|\le\eta_k$ 及 $\|Bx_k-\widetilde B_k\|\le\theta_k$，本节估计中应取 $\rho_k=\eta_k+\theta_k$。若仅计算近似方程的残差而未控制前向取值误差，则不能据此声称已控制原方程的残差。

## 175.4 移动目标选择及多项式日程

令 $e_k=\|x_k-z_{\varepsilon_k}\|$、$\varepsilon_k>0$ 趋于零，步长可变且满足 $0<\tau_k\le2\beta$。利用第2–3节的收缩与残差估计，以及第1节相邻正则化路径点的距离估计，可得

$$
e_{k+1}\le q_ke_k+d_k+\tau_kq_k\rho_k,\qquad
d_k=D\frac{|\varepsilon_{k+1}-\varepsilon_k|}
{\max(\varepsilon_{k+1},\varepsilon_k)}.
$$

故在

$$
\sum_k(1-q_k)=\infty,\qquad
d_k/(1-q_k)\to0,\qquad \rho_k/\varepsilon_k\to0
$$

的条件下，记 $b_k=d_k+\tau_kq_k\rho_k$。由 $\tau_kq_k/(1-q_k)=1/\varepsilon_k$，知 $b_k/(1-q_k)\to0$。第174章标量跟踪引理适用：给定任意 $\eta>0$，充分大的 $k$ 满足 $b_k\le\eta(1-q_k)$，故 $(e_{k+1}-\eta)_+\le q_k(e_k-\eta)_+$。由 $\log q_k\le-(1-q_k)$，从任意有限起点开始的乘积趋零，故 $\limsup e_k\le\eta$；令 $\eta\downarrow0$ 得 $e_k\to0$。结合 $\varepsilon_k\to0$ 及静态路径的强收敛，得到

$$
\boxed{x_k\longrightarrow P_Za\quad\text{强收敛于 }H.}
$$

一类适用的参数序列是 $\varepsilon_k=\varepsilon_0(k+1)^{-r}$、$\varepsilon_0>0$、$0<r<1$、$0<\tau_{\min}\le\tau_k\le2\beta$。由 $1-q_k=\tau_k\varepsilon_k/(1+\tau_k\varepsilon_k)$ 得 $1-q_k\ge\tau_{\min}\varepsilon_0(k+1)^{-r}/(1+2\beta\varepsilon_0)$，故级数发散。相对参数变化满足 $1-(1+1/(k+1))^{-r}\le r/(k+1)$（由导数绝对值上界），故 $d_k\le Dr/(k+1)$，与收缩量之比为 $O((k+1)^{r-1})\to0$。因此 $\rho_k=o(\varepsilon_k)$ 足以保证上述强收敛选择定理的条件。

若进一步 $\rho_k=O((k+1)^{-1})$，则扰动 $d_k+\tau_kq_k\rho_k=O((k+1)^{-1})$。由第174章的多项式递推，$e_k=O((k+1)^{r-1})$。若 $A+B$ 满足第173章静态局部零点误差界，则 $\|z_{\varepsilon_k}-z_*\|=O((k+1)^{-r/2})$，因此 $r=2/3$ 给 $O(k^{-1/3})$ 的总误差上界；若零点唯一，静态界为 $O((k+1)^{-r})$，$r=1/2$ 给 $O(k^{-1/2})$。以上结论来自动态跟踪收缩和静态误差的合成，不声称已达到所有前向后向分裂算法的最优复杂度。

## 175.5 一个可以直接核对的非唯一解例子

令 $H=\mathbb R^d$，$A=N_C$，其中 $C$ 为非空闭凸集；$B=\nabla g$，$g$ 为凸可微且梯度余强单调的目标。则 $Z=\arg\min_{x\in C}g(x)$（若非空），因为凸一阶不等式与法锥最优性条件等价。法锥算子任意正尺度的预解均为相应集合的投影，所以锚定前向后向步简化为

$$
x_{k+1}=P_C\left(\frac{x_k-\tau_k\nabla g(x_k)+\tau_k\varepsilon_k a}
{1+\tau_k\varepsilon_k}\right).
$$

考虑下列可显式求解的例子 $C=H=\mathbb R^2$、$g(x)=\lambda x_1^2/2$，$\lambda>0$，$B(x)=(\lambda x_1,0)$。该映射 $\beta=1/\lambda$ 余强单调，$Z=\{(0,x_2):x_2\in\mathbb R\}$，锚点 $a=(a_1,a_2)$ 的最近零点为 $(0,a_2)$。静态解为

$$
z_\varepsilon=(\varepsilon a_1/(\lambda+\varepsilon),a_2).
$$

对任意精确更新，两个坐标分别满足 $x_{k+1,1}=[(1-\tau_k\lambda)x_{k,1}+\tau_k\varepsilon_k a_1]/(1+\tau_k\varepsilon_k)$ 与 $x_{k+1,2}-a_2=q_k(x_{k,2}-a_2)$。若 $\sum_k(1-q_k)=\infty$，则第二坐标误差为初始误差乘 $\prod_{j<k}q_j\to0$；在第4节跟踪条件下，第一坐标收敛于0。因而整体收敛于 $(0,a_2)$。与之相比，不含锚定项的精确前向后向步在第二坐标上是恒等映射，永久保留初值而非指定锚点坐标。

余强单调性是上述单次前向非扩张估计的核心。某些单调 Lipschitz 映射（例如旋转的反对称线性算子）不存在任何正的余强单调常数，因而单次前向步骤可以增大距离。下一章将用第二次前向校正处理这一更一般的情况。

## 习题

<div data-mb-exercise="ch175-ex01">

证明余强单调蕴含 Lipschitz 性，并用收缩方程和 Minty 定理证明 $A+B$ 的极大单调性。

</div>

<div data-mb-exercise="ch175-ex02">

推导锚定前向后向映射、收缩因子，验证静态正则点是其唯一不动点。

</div>

<div data-mb-exercise="ch175-ex03">

建立实际图方程残差的位置误差估计，解释显式 $Bx_k$ 项的抵消。

</div>

<div data-mb-exercise="ch175-ex04">

证明可变尺度跟踪的强选择；验证幂型正则化序列的条件并给出定量误差估计。

</div>

<div data-mb-exercise="ch175-ex05">

将方法应用于约束凸优化，计算给定二维非唯一解示例的静态路径及第二坐标选择机制。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十五章)
