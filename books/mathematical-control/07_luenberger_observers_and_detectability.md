# 第七章　只看到一个温度读数，怎样让状态估计追上来

两个相互换热的水箱只装一支温度计。另一只水箱的温度并没有被直接测量，但它会改变已测水箱升温或降温的速度。把一个模型与真实水箱并行运转，并将模型读数与温度计的差送回模型，就可以纠正初始的温度估计。另一种情形是某个隐藏方向根本不会反映在读数里：这时仍可能得到渐近正确的估计，条件是这个方向的差异无需观测就会自己衰减。

## 7.1 用预测读数与真实读数的差纠偏

取有限维实线性系统
$$
\dot x=Ax+Bu,\qquad y=Cx ,
$$
输入 $u$ 已知。用估计 $\widehat x$ 预测读数 $C\widehat x$，令
$$
\dot{\widehat x}=A\widehat x+Bu+L(y-C\widehat x). \tag{7.1}
$$
这叫全阶状态观测器，$L$ 为增益矩阵。取误差 $e=x-\widehat x$，相减立刻有 $\dot e=(A-LC)e$。这样不用先解决输入怎样变化：共同的真实输入项已在误差方程里抵消。由第四章，误差对所有初值指数衰减当且仅当 $A-LC$ 为 Hurwitz。

## 7.2 可观测时，用 Gram 矩阵直接构造增益

**定理 7.1（可观测部分的构造性观测器）。** 若 $n$ 维的 $(A,C)$ 满足 $\bigcap_{k=0}^{n-1}\ker(CA^k)=\{0\}$，取 $\alpha>\|A\|_2$（并取 $\alpha>0$）。令 $D=A+\alpha I$ 并置
$$
P=\int_0^\infty e^{-D^{\mathsf T}t}C^{\mathsf T}C e^{-Dt}\,dt,\qquad
L=P^{-1}C^{\mathsf T}. \tag{7.2}
$$
则 $P$ 正定，且误差满足 $e(t)^{\mathsf T}Pe(t)\le e^{-2\alpha t}e(0)^{\mathsf T}Pe(0)$。

**证明。** 因 $-D$ 为 Hurwitz，由命题 4.1 积分收敛。如果 $v^{\mathsf T}Pv=0$，非负连续函数 $\|Ce^{-Dt}v\|^2$ 的积分为零，故 $Ce^{-Dt}v=0$ 对所有 $t\ge0$。在零点求导得 $CD^k v=0$ 对所有 $k$。由 $A=D-\alpha I$ 与二项展开得 $CA^kv=0$，可观测性迫使 $v=0$。所以 $P$ 正定。对被积矩阵的指数求导并从零积到无穷，可知 $D^{\mathsf T}P+PD=C^{\mathsf T}C$。于是
$$
(A-LC)^{\mathsf T}P+P(A-LC)=-2\alpha P-C^{\mathsf T}C .
$$
沿误差解求导并乘上 $e^{2\alpha t}$，就得到所求估计。该构造证明可行性及指数率，并未说高增益对有噪读数是最优的。

## 7.3 看不见的方向若稳定，仍可渐近估计

**定理 7.2（可检测性）。** 记
$$
N=\bigcap_{k=0}^{n-1}\ker(CA^k).
$$
存在使 $A-LC$ 为 Hurwitz 的实增益 $L$，当且仅当 $A$ 限制在 $N$ 上的全部特征值实部为负（若 $N=\{0\}$，该条件自动成立）。这个较弱的条件称为可检测性。

**证明。** Cayley–Hamilton 定理表明 $N$ 对 $A$ 不变：对 $v\in N$，$C A^k A v=0$ 当 $k<n-1$ 显然，而 $k=n-1$ 处用 $A^n$ 是低次幂的线性组合。因此 $A-LC$ 在 $N$ 上始终等于 $A$，若其限制不稳定就没有观察纠正可用。反过来，按 $N^\perp\oplus N$ 取实正交坐标，有
$$
A=\begin{pmatrix}A_o&0\\ A_{no}&A_n\end{pmatrix},
\qquad C=(C_o,\ 0).
$$
可见块 $(A_o,C_o)$ 可观测：若可见向量 $v$ 对 $C_oA_o^k$ 全部不可见（只需检查到该块维度减一，再用 Cayley–Hamilton），则 $(v,0)$ 对 $CA^k$ 也全不可见。这同时位于 $N$ 与 $N^\perp$，故为零。在 $A_o$ 非空时用定理 7.1 取 $L_o$，在 $N$ 块取 $L_n=0$。矩阵 $A-LC$ 依然块下三角，对角块 $A_o-L_oC_o$ 与 $A_n$ 都 Hurwitz，故全矩阵 Hurwitz。在任一块为空时，只保留非空块即可。

**例 7.3（永远不知道初值，但仍能追上）。** 若 $A=\operatorname{diag}(1,-3)$，$C=(1,0)$，输出从未包含第二坐标的初值，故不可观测。取 $L=(2,0)^{\mathsf T}$，误差矩阵为 $\operatorname{diag}(-1,-3)$，两误差都衰减。相反，若第二个对角元改为正数，不论怎样放大温度计读数纠偏，都无法稳定第二个隐藏方向。

### 延伸阅读

[MIT 6.011：State Observers and State Feedback](https://ocw.mit.edu/courses/6-011-introduction-to-communication-control-and-signal-processing-spring-2010/205766623e6e6edc42f9b6d129f18d30_MIT6_011S10_chap06.pdf) 展开有限维线性估计。本章只用无模型误差的确定性方程，可检测性不替代对测量噪声的评估。

## 习题

<div data-mb-exercise="ch07-ex01">

**7.1** 取 $A=\begin{pmatrix}-2&1\\1&-2\end{pmatrix},\ C=(1,0)$。验证可观测性，并求一个增益 $L$，使 $A-LC$ 的两个特征值分别为 $-3,-4$。

</div>

<div data-mb-exercise="ch07-ex02">

**7.2** 在例 7.3 的 $A=\operatorname{diag}(1,-3)$ 下，求使误差指数衰减的全部 $L=(\ell_1,\ell_2)^{\mathsf T}$。若隐藏的对角元改成 $0$，是否仍可使误差指数衰减？

</div>

<div data-mb-exercise="ch07-ex03">

**7.3** 对标量 $A=a,\ C=c\ne0$，取 $a+\alpha>0$ 且 $\alpha>0$。直接求（7.2）的 $P,L,A-LC$，核对实际衰减率不比 $\alpha$ 小。

</div>

<div data-mb-exercise="ch07-ex04">

**7.4** 若 $C=(1,0,0)$ 且 $A=\begin{pmatrix}0&1&0\\-2&-3&0\\a&b&-\gamma\end{pmatrix}$，求不可观测子空间。判定何种 $\gamma$ 时可检测，解释 $a,b$ 不影响此条件的原因。

</div>

<div data-mb-exercise="ch07-ex05">

**7.5** 两条系统轨道使用同一个已知输入。证明它们的输出对所有 $t\ge0$ 一致，当且仅当初值差位于 $N$。在可检测假设下，这类无法通过输出来区分的轨道，其状态差会怎样变化？

</div>
