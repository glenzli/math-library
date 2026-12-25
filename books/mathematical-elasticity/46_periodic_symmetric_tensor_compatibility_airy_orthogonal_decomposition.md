# 第四十六章　给定一张周期对称应变场，怎样精确判断它是不是某个周期位移的对称梯度

第七章在单连通平面区域上由相容微分算子恢复位移，并用 Airy 势表示无散度对称应力；第四十二章则用环面 Fourier 系数证明周期 Korn 恒等式。本章把两种观点组合起来：在二维周期域，每个非零波数上的对称矩阵只有三个独立方向，其中两个是位移可产生的对称梯度，剩余一个由 Airy 势表示。由此得到完整的周期相容判据、唯一位移恢复以及不可相容部分的精确正交距离。它同时显示只检查局部微分算子还不够，必须另行处理周期零模。

## 46.1　相容算子与 Fourier 坐标

沿用第42章的归一化周期空间 $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$，积分测度为 $(2\pi)^{-2}dx$。记 $L^2_{\rm sym}$ 为实对称 $2\times2$ 矩阵值的周期平方可积场，内积为 $\langle E,F\rangle=\int E:F$，即逐点 Frobenius 内积再积分。对任意 $E\in L^2_{\rm sym}$，在分布意义定义
$$
 \operatorname{inc}E=\partial_{22}E_{11}-2\partial_{12}E_{12}
                                      +\partial_{11}E_{22}.
 \tag{46.1}
$$
这就是第七章的二维 Saint-Venant 相容算子。其输出为均值零的分布 $\dot H^{-2}_0$。对任一周期 $u\in H^1$，有 $\operatorname{inc}\varepsilon(u)=0$，可直接用偏导交换验证。并且 $\int\varepsilon(u)=0$，因为任意周期偏导的积分为零。因此两个条件都是必要的。

令 $k\in\mathbb Z^2$ 且 $k\ne0$，取波数正交基
$$
 n=k/|k|,\quad t=Jn,\quad
 J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$
对 Fourier 对称矩阵系数 $E_k$，用实基转写为复数分量
$E_{nn}=n^{\mathsf T}E_kn$、$E_{nt}=n^{\mathsf T}E_kt$、$E_{tt}=t^{\mathsf T}E_kt$，三者依赖波数，暂省略下标。因为 $E_k$ 对称，平方 Frobenius 范数为 $|E_{nn}|^2+2|E_{nt}|^2+|E_{tt}|^2$。对非零频率，(46.1) 的符号恰为
$$
 (\operatorname{inc}E)_k=-|k|^2 E_{tt}.
 \tag{46.2}
$$
确实 $t=(-k_2,k_1)/|k|$，展开右侧就是 $-k_2^2E_{11,k}+2k_1k_2E_{12,k}-k_1^2E_{22,k}$。此式同时证明 $\|\operatorname{inc}E\|_{\dot H^{-2}}\le\|E\|_2$。

## 46.2　完整的周期位移相容判据

对位移系数 $u_k=u_n n+u_t t$，由 $i k$ 的导数符号，
$$
 \varepsilon(u)_k=i|k|\left[
       u_n\,n\otimes n+\tfrac12 u_t(n\otimes t+t\otimes n)\right].
 \tag{46.3}
$$
所以可兼容位移的每个非零应变系数在 $tt$ 分量上必为零，并且任意满足这一条件的矩阵都可以在该频率唯一恢复 $u_k$。

**定理46.1（周期对称梯度的像）。** 对 $E\in L^2_{\rm sym}(\mathbb T^2)$，存在周期位移 $u\in\dot H^1_0(\mathbb T^2;\mathbb R^2)$ 使 $\varepsilon(u)=E$，当且仅当
$$
 E_0=0,\qquad \operatorname{inc}E=0 .
 \tag{46.4}
$$
此时位移唯一，非零的 Fourier 系数为
$$
 u_k=\frac{E_{nn}n+2E_{nt}t}{i|k|},\qquad
 \|\nabla u\|_2\le\sqrt2\|E\|_2 .
 \tag{46.5}
$$

**证明。** 必要性已说明。反向由 (46.2) 得所有非零频率的 $E_{tt}=0$，并用 (46.5) 定义 $u_k$、$u_0=0$。当 $k$ 取反时，$n,t$ 同时变号、$E_{nn},E_{nt}$ 取共轭，因此对应 $u_{-k}$ 正是 $u_k$ 的共轭（因 $i$ 在共轭下也变号），故可构成实周期分布。对每个非零 $k$，
$$
 |k|^2|u_k|^2=|E_{nn}|^2+4|E_{nt}|^2
               \le 2(|E_{nn}|^2+2|E_{nt}|^2)=2|E_k|^2 .
$$
求和保证 $u\in\dot H^1_0$ 并得 (46.5)。代回 (46.3) 恢复所有非零应变模态，零模因条件为零；故满足所需等式。唯一性由第42章 Korn 恒等式在均值零空间的严格性得到，或直接观察 (46.3) 在每个非零模态上对位移单射。证毕。

注意常对称矩阵场即使 $\operatorname{inc}E=0$，仍不满足第二个关于均值的要求，除非该场为零。它可以是非周期仿射位移 $u(x)=Ex$ 的应变，但仿射函数一般不是环面上的周期位移。这是周期拓扑所附加的整体相容障碍。

## 46.3　无散度对称场与周期 Airy 势

对标量周期场 $\Phi\in\dot H^2_0$ 定义
$$
 \mathcal A\Phi
 =J^{\mathsf T}D^2\Phi\,J
 =\begin{pmatrix}\partial_{22}\Phi&-\partial_{12}\Phi\\
                  -\partial_{12}\Phi&\partial_{11}\Phi\end{pmatrix}.
 \tag{46.6}
$$
这与第七章的 Airy 应力表示相同，以下作为一个对称张量的线性算子而不仅是特定应力变量使用。其 Fourier 系数为
$$
 (\mathcal A\Phi)_k=-|k|^2\Phi_k\,t\otimes t
        \quad(k\ne0).
 \tag{46.7}
$$
故 $\operatorname{div}\mathcal A\Phi=0$（矩阵乘波数为零）、均值零，且
$$
 \|\mathcal A\Phi\|_2=\|\Phi\|_{\dot H^2_0},\qquad
 \operatorname{inc}\mathcal A\Phi=\Delta^2\Phi .
 \tag{46.8}
$$
第二式也可由 (46.2) 与 (46.7) 相乘得到 $|k|^4\Phi_k$。

**命题46.2（周期无散度对称场的完全表示）。** 对 $F\in L^2_{\rm sym}$，
$$
 \operatorname{div}F=0
 \quad\Longleftrightarrow\quad
 F=F_0+\mathcal A\Phi\quad\text{有唯一 }\Phi\in\dot H^2_0 .
 \tag{46.9}
$$

**证明。** 右侧显然无散度。反向，非零频率的无散度意味着 $F_k k=0$。因为 $F_k$ 对称，采用正交基 $(n,t)$ 后，$nn,nt$ 分量均必须为零，只有 $tt$ 分量可非零。置 $\Phi_k=-F_{tt}/|k|^2$、$\Phi_0=0$，有实共轭对称关系，且由 Parseval 得 $\sum_{k\ne0}|k|^4|\Phi_k|^2\le\|F\|_2^2$，所以 $\Phi$ 属于所需空间。代入 (46.7) 即得表示，且每个非零系数唯一。证毕。

一般简单连通平面区域的 Airy 势可以相差仿射函数，而周期表示的零平均规范排除了常数和非周期仿射项。非零常应力必须作为 (46.9) 的零模显式补回，不能把它假设成某个周期势的 Hessian。

## 46.4　对称场的周期正交分解与不可相容量

**定理46.3（完整正交分解）。** 每个 $E\in L^2_{\rm sym}$ 有唯一分解
$$
 E=E_0+\varepsilon(u)+\mathcal A\Phi ,
 \qquad
 u\in\dot H^1_0,\quad \Phi\in\dot H^2_0,
 \tag{46.10}
$$
三项彼此 $L^2$ 正交。势满足
$$
 \Delta^2\Phi=\operatorname{inc}E,\qquad
 \Phi_k=\frac{(\operatorname{inc}E)_k}{|k|^4}\quad(k\ne0).
 \tag{46.11}
$$
其中位移由所有非零 $E_{nn},E_{nt}$ 分量的 (46.5) 定义，不要求总应变满足相容条件。于是到周期对称梯度闭子空间的距离有精确公式
$$
 \inf_{v\in\dot H^1_0}\|E-\varepsilon(v)\|_2^2
   =|E_0|^2+\|\operatorname{inc}E\|_{\dot H^{-2}_0}^2 .
 \tag{46.12}
$$

**证明。** 对非零频率把 $E_k$ 分成
$E_{nn}n\otimes n+E_{nt}(n\otimes t+t\otimes n)$ 与 $E_{tt}t\otimes t$。前者恰是 (46.5) 定义的位移的对称梯度；后者由 $\Phi_k=-E_{tt}/|k|^2$ 的 Airy 势给出。该势属于 $\dot H^2_0$，位移属于 $\dot H^1_0$，由逐频率平方和估计同定理46.1、命题46.2。非零频率的两部分逐频率 Frobenius 正交，零模与非零模也正交，得 (46.10) 及其唯一性。再使用 (46.2)，势系数满足 (46.11)。

由 (46.10)，对任意允许位移 $v$，
$$
 \|E-\varepsilon(v)\|_2^2
 =|E_0|^2+\|\mathcal A\Phi\|_2^2
                +\|\varepsilon(u-v)\|_2^2 ,
$$
所以最小值在 $v=u$ 达到。而 $\|\mathcal A\Phi\|_2^2
=\sum_{k\ne0}|k|^4|\Phi_k|^2
=\sum_{k\ne0}|(\operatorname{inc}E)_k|^2/|k|^4
=\|\operatorname{inc}E\|_{\dot H^{-2}}^2$，得 (46.12)。最后，对称梯度像是闭的，可以由 (46.4) 说明：均值与 $\operatorname{inc}:L^2\to\dot H^{-2}_0$ 均连续，两个核的交为闭子空间。证毕。

对应张量的正交补就是无散度张量（(46.9)）也可通过积分分部直接验证：$\langle F,\varepsilon(v)\rangle=-\langle \operatorname{div}F,v\rangle$，对称性保证对称梯度和完整梯度给同一配对，对各均值零的 $v$ 恒零迫使分布散度为零（散度本身的均值自动为零）。在下一章，若 Frobenius 距离改为正定材料二次能量范数，正交补将在应力变量而不是应变变量上体现。

## 习题

<div data-mb-exercise="ch46-ex01">

**练习 46.1。** 对 $E(x)=\operatorname{diag}(0,\cos x_1)$，直接求 $\operatorname{inc}E$，判断周期相容性，并求其到周期对称梯度空间的 $L^2$ 距离。

</div>

<div data-mb-exercise="ch46-ex02">

**练习 46.2。** 取 $E_{11}=\cos x_1,E_{12}=E_{21}=\sin x_1,E_{22}=0$。证明存在均值零周期位移产生此应变，并直接找出该位移。

</div>

<div data-mb-exercise="ch46-ex03">

**练习 46.3。** 对任意均值零 $\Phi\in\dot H^2_0$，直接从 Fourier 符号核对 (46.8)，并说明 $\mathcal A\Phi$ 与所有对称梯度正交。

</div>

<div data-mb-exercise="ch46-ex04">

**练习 46.4。** 固定非零常对称矩阵 $E_0$，证明相容算子为零，却不可能由全周期位移产生。若允许在无限覆盖空间 $\mathbb R^2$ 取仿射位移，给出一个产生它的位移。

</div>

<div data-mb-exercise="ch46-ex05">

**练习 46.5。** 给定 $E(x)=\begin{pmatrix}1+\cos x_1&\sin x_1\\\sin x_1&2+\cos x_1\end{pmatrix}$，求 (46.10) 的三部分及到周期应变空间的距离平方。

</div>
