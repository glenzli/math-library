# 第二百九十六章 增广 Lagrangian、Schur 逆恒等式与罚法误差

离散 Stokes 和一般约束优化中的鞍点系统可通过 Schur 补或投影法求解。如果希望压力 Schur 补更加接近简单的质量矩阵，可以在速度方程中加入与约束残量有关的增广项。这一增广在保持约束方程时不会改变精确解，但若删去约束方程则会成为罚法近似。本章证明增广 Schur 逆的精确恒等式，分析压力和速度两块谱尺度的权衡，并定量区分增广与单独罚法。

## 296.1 增广系统保持原来的精确解

设 $A$ 对称正定、$B$ 满行秩、压力权重矩阵 $W$ 对称正定。考虑一般对称鞍点系统

$$
Au+B^\mathsf T p=f,\qquad Bu=g.
$$

取增广参数 $\gamma>0$，定义

$$
A_\gamma=A+\gamma B^\mathsf T W^{-1}B,\qquad
f_\gamma=f+\gamma B^\mathsf T W^{-1}g.
$$

若在第一方程两端分别增加 $\gamma B^\mathsf TW^{-1}Bu$ 与 $\gamma B^\mathsf TW^{-1}g$，同时保留 $Bu=g$，得等价系统

$$
A_\gamma u+B^\mathsf Tp=f_\gamma,\qquad Bu=g.
$$

任何原系统解因满足约束而满足增广系统；反过来用第二式直接减去增广项即回到原系统。由于额外矩阵半正定，$A_\gamma$ 仍严格正定。

关键是保持同一约束与对应的右端修正。当 $g\ne0$，如果只在矩阵中增广而忘了相应载荷，所得系统的精确解一般不再等于原解。若删去第二方程及压力未知量而只求增广速度方程，则构成近似罚法，本章后面会单独分析。

## 296.2 Schur 逆的精确变换

原压力 Schur 补 $S=BA^{-1}B^\mathsf T$，增广后的为 $S_\gamma=BA_\gamma^{-1}B^\mathsf T$。两者均因 $B$ 满行秩而严格正定。直接计算

$$
A_\gamma A^{-1}B^\mathsf T
=B^\mathsf T(I+\gamma W^{-1}S).
$$

矩阵 $I+\gamma W^{-1}S$ 与对称正定矩阵 $I+\gamma W^{-1/2}SW^{-1/2}$ 相似，故可逆。两边乘相应逆矩阵，再左乘 $B$，得到

$$
S_\gamma=S(I+\gamma W^{-1}S)^{-1}.
$$

对其取逆，顺序不可错误交换：

$$
\boxed{S_\gamma^{-1}=S^{-1}+\gamma W^{-1}.}
$$

这一步不要求 $S,W$ 可交换。它明确表明增广后的逆 Schur 补包含原压力逆与一个可直接由压力质量型矩阵提供的附加项。比如如果 $\gamma W^{-1}$ 占主导，$S_\gamma$ 就可能更接近 $\gamma^{-1}W$。

## 296.3 压力块的谱聚集与速度块的代价

设具有已有可靠谱夹逼 $mW\preceq S\preceq MW$，$0<m\le M$（本节的大写常数 $M$ 表示上界，不是质量矩阵）。设 $T=W^{-1/2}SW^{-1/2}$，则其谱在 $[m,M]$。由上一节逆公式，增广后归一化 Schur 补满足

$$
W^{-1/2}S_\gamma W^{-1/2}=(T^{-1}+\gamma I)^{-1}.
$$

因此每个原特征值 $t$ 被变换为 $t/(1+\gamma t)$。函数对 $t>0$ 单调增，故

$$
\frac{m}{1+\gamma m}W\preceq S_\gamma
\preceq\frac{M}{1+\gamma M}W.
$$

相对于 $W$ 的谱条件数上界为

$$
\frac{M(1+\gamma m)}{m(1+\gamma M)},
$$

当 $\gamma$ 增大时不增并趋于1。这解释了增广 Lagrangian 中压力 Schur 补有望采用简单近似的原因。

但从速度块来看，

$$
A^{-1/2}A_\gamma A^{-1/2}
=I+\gamma C^\mathsf T C,\qquad C=W^{-1/2}BA^{-1/2}.
$$

$CC^\mathsf T=T$，所以 $C^\mathsf T C$ 的非零特征值就是 $T$ 的正特征值。若 $\ker B$ 非零，速度归一化矩阵还有特征值1，而其他特征值介于 $1+\gamma m$ 和 $1+\gamma M$。这时相对于原 $A$ 的速度块条件数恰为 $1+\gamma\lambda_{\max}(T)$。若零空间为空，则下界为 $1+\gamma m$，情况不同。因而增广并不是无代价的谱改善：它把一部分压力系统困难转移至速度系统，实际预条件器需要有效处理额外的散度惩罚项。

## 296.4 仅罚速度方程产生什么近似解

若不保留压力乘子，单独解

$$
A_\gamma u_\gamma=f_\gamma,
$$

并定义诱导压力 $p_\gamma=\gamma W^{-1}(Bu_\gamma-g)$。重新展开方程可知 $Au_\gamma+B^\mathsf Tp_\gamma=f$，即原速度动量方程恰好满足，但约束缺陷为 $Bu_\gamma-g=\gamma^{-1}W p_\gamma$。与原精确解相减，

$$
u_\gamma-u=A^{-1}B^\mathsf T(p-p_\gamma),\qquad
S(p-p_\gamma)=\gamma^{-1}Wp_\gamma.
$$

所以

$$
(S+\gamma^{-1}W)p_\gamma=Sp.
$$

在 $W$ 内积下归一化，写 $z=W^{1/2}p$、$z_\gamma=W^{1/2}p_\gamma$，得 $z_\gamma=(T+\gamma^{-1}I)^{-1}Tz$。其特征滤波因子 $t/(t+\gamma^{-1})$ 在 $(0,1)$，误差因子为 $1/(1+\gamma t)$。因此

$$
\|p-p_\gamma\|_W\le\frac{\|p\|_W}{1+\gamma m},\qquad
\|p_\gamma\|_W\le\|p\|_W.
$$

速度能量误差恰有 $\|u_\gamma-u\|_A^2=(p-p_\gamma)^\mathsf T S(p-p_\gamma)$，故

$$
\|u_\gamma-u\|_A\le\frac{\sqrt M}{1+\gamma m}\|p\|_W.
$$

约束缺陷则满足 $\|Bu_\gamma-g\|_{W^{-1}}=\gamma^{-1}\|p_\gamma\|_W\le\gamma^{-1}\|p\|_W$。这些界说明单独罚法可随 $\gamma$ 增大而逼近原解，但有限 $\gamma$ 时通常并不精确满足散度约束，并且误差界依赖原压力及 Schur 稳定性尺度。

## 296.5 简单例子与实施时的误差边界

设 $A=I_2$、$B=(1,0)$、$W=1$，$f=(2,1)^\mathsf T$、$g=0$。原约束给 $u_1=0$，第二速度方程得 $u_2=1$，第一方程给 $p=2$，原 Schur 补 $S=1$。

取 $\gamma=4$，增广矩阵为 $\operatorname{diag}(5,1)$，增广系统保留约束后仍有相同原解 $(u,p)=((0,1),2)$。增广 Schur 补成为 $1/5$，满足 $S_\gamma^{-1}=1+4=5$。但如果只解罚速度方程，则得到 $u_\gamma=(2/5,1)$、$p_\gamma=4(2/5)=8/5$，因此压力误差和速度约束缺陷均为 $2/5$，确实不会在有限参数下完全消失。

在实际计算中，增广速度块的近似求解误差、压力预条件误差以及罚法模型误差应分别控制。上面的等价性与 Schur 恒等式针对精确代数矩阵；若用近似 $W^{-1}$ 形成增广矩阵，要核对是否在右端使用相同的近似以及该近似是否仍然对称正定，保持相同的约束抵消关系。

## 习题

<div data-mb-exercise="ch296-ex01">

设 $A=I_2$、$B=(1,1)$、$W=1$、$\gamma=3$。计算原 Schur 补与增广 Schur 补，并核对逆恒等式。

</div>

<div data-mb-exercise="ch296-ex02">

若 $m=1/2,M=4$ 为原归一化 Schur 谱上下界，取 $\gamma=2$。求增广后的归一化谱区间及条件数上界；再假设速度零散度子空间非空，求相对于原速度矩阵 $A$ 的增广速度条件数上界。

</div>

<div data-mb-exercise="ch296-ex03">

设 $A=I_2,B=(1,0),W=1,f=(0,1)^\mathsf T,g=2$，取 $\gamma=3$。求原系统的速度压力解及正确增广系统的速度右端。如果只改变矩阵不修正右端，同时保留原 $Bu=g$，会得到怎样的压力？

</div>

<div data-mb-exercise="ch296-ex04">

沿用第296.5节模型，取 $\gamma=9$ 而只求罚速度方程。计算诱导压力、散度缺陷和速度能量误差，并核对本章压力误差上界。

</div>

<div data-mb-exercise="ch296-ex05">

设 $m=1,M=5$、$\|p\|_W\le2$。若希望罚法速度能量误差由本章的上界认证为不超过0.1，求所需 $\gamma$ 的充分下界，并说明这是否保证罚法精确满足原约束。

</div>

[本章习题解答](SOLUTIONS.md#第二百九十六章)
