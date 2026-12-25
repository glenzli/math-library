# 第二百二十四章 Riccati 的 Newton–Kleinman 迭代、稳定单调轨道与有限残差

上一章确立了连续代数 Riccati 方程稳定解的唯一性及原残差认证。与一般非线性方程的 Newton 法不同，这类矩阵方程的线性化恰是 Lyapunov 算子；在明确的正性和稳定初值条件下，精确 Newton 迭代还形成从上方逼近稳定根的单调序列。本章推导这个结论，并讨论不精确线性求解怎样使原残差结构发生变化。

## 224.1 线性化除去二次余项

仍采用 $G=G^T\succeq0,Q=Q^T\succ0$。对实对称增量 $D$，

$$
\mathcal R(X+D)=\mathcal R(X)+(A-GX)^TD+D(A-GX)-DGD.
$$

所以 Riccati 残差的 Fréchet 导数为 $D\mapsto A_X^TD+DA_X$，其中 $A_X=A-GX$，误差恰为二次项 $-DGD$。一次 Newton 校正要求

$$
A_X^TD+DA_X=-\mathcal R(X).
$$

如果 $A_X$ 稳定，这一 Lyapunov 方程存在唯一的实对称解。把 $X_+=X+D$ 代入并整理，可得到等价的更新形式

$$
A_X^TX_++X_+A_X=-(Q+XGX).
$$

右端负号以内严格正定，所以积分解给 $X_+\succ0$。此外精确校正满足

$$
\mathcal R(X_+)=-DGD\preceq0.
$$

这带来一个关键性质：新的闭合矩阵 $A_{X_+}$ 稳定。事实上

$$
A_{X_+}^TX_++X_+A_{X_+}
=\mathcal R(X_+)-Q-X_+GX_+\preceq-Q\prec0.
$$

由于 $X_+\succ0$，第219章的能量证明适用。

## 224.2 从任意给定稳定对称初值开始的单调收敛

假定已经给定一个实对称 $X_0$，使 $A-GX_0$ 稳定；此处不证明这样的初值对任意 $A,G$ 都存在。对所有 $k\ge0$，令 $A_k=A-GX_k$，通过精确 Lyapunov 方程

$$
A_k^TX_{k+1}+X_{k+1}A_k=-(Q+X_kGX_k)
$$

定义迭代序列。由上一节，每一步可以执行，且从 $k=1$ 起 $X_k\succ0$、$\mathcal R(X_k)\preceq0$，各闭合矩阵均稳定。

对 $k\ge1$，令 $D_k=X_{k+1}-X_k$，则

$$
A_k^TD_k+D_kA_k=-\mathcal R(X_k)\succeq0.
$$

由于 $A_k$ 稳定，Lyapunov 积分的符号方向给

$$
D_k=\int_0^\infty e^{tA_k^T}\mathcal R(X_k)e^{tA_k}\,dt\preceq0.
$$

于是

$$
X_1\succeq X_2\succeq X_3\succeq\cdots\succeq0 .
$$

这个序列在有限维中收敛：对每个向量，二次型单调下降且有下界；由极化恒等式可得所有矩阵元极限，因此也在谱范数下收敛到某个 $X_\ast\succeq0$。因为 $D_k\to0$，有 $\mathcal R(X_{k+1})=-D_kGD_k\to0$，从而由多项式连续性 $\mathcal R(X_\ast)=0$。

若 $X_\ast$ 有非零零特征向量 $v$，则 $X_\ast v=0$，原方程沿 $v$ 的二次型会给 $v^TQv=0$，与 $Q\succ0$ 矛盾。所以 $X_\ast\succ0$，并因

$$
(A-GX_\ast)^TX_\ast+X_\ast(A-GX_\ast)=-(Q+X_\ast GX_\ast)\prec0
$$

得到严格稳定性。由第223章的唯一性定理，它就是唯一稳定根。该证明特别依赖 $Q\succ0$、$G\succeq0$ 和已知稳定初值；不能直接推广到没有这些条件的任意代数 Riccati 方程。

## 224.3 单侧残差的独立误差认证

对于已稳定的候选 $X$，如果还认证 $\mathcal R(X)\preceq0$，就可以在上述迭代的证明中直接从 $X$ 出发。设 $Y$ 是唯一稳定根，则序列从当前 $X$ 开始单调下降到 $Y$（因为该候选本身已经有非正残差），故 $E=X-Y\succeq0$。

再用展开公式对 $X-E=Y$，

$$
A_X^T E+EA_X=\mathcal R(X)-EGE\preceq\mathcal R(X)\preceq0 .
$$

这条方向表示的是由残差给出的下界，而非可直接用来认证解误差上界。不过从新的 Lyapunov 下一步可以得到严格的另一形式：将 $D=-E$ 代入原方程后，误差满足上式，因此

$$
E=\int_0^\infty e^{tA_X^T}\bigl(-\mathcal R(X)+EGE\bigr)e^{tA_X}dt.
$$

若 $A_X$ 有已证 $\|e^{tA_X}\|_2\le M_Xe^{-\alpha_Xt}$，则

$$
\|E\|_2\le c_X\bigl(\|\mathcal R(X)\|_2+\|G\|_2\|E\|_2^2\bigr),
\qquad c_X=\frac{M_X^2}{2\alpha_X}.
$$

这是一个隐式误差不等式，单靠它不能排除误差较大的根支。要取得纯后验的上界，可以先选择候选周围的半径 $h>0$，证明局部修正映射是自映射且收缩。例如第224.4节将此思路写成一个明确验证规则。这里只凭单侧残差得到了相对真实稳定根的 Loewner 上界 $X\succeq Y$，不能把 Lyapunov 下一步的修正范数直接声称为整个剩余误差上界。

## 224.4 不精确更新以及局部存在性证书

若计算得到实对称近似增量 $\widehat D$，已认证的线性化原残差为

$$
\|A_X^T\widehat D+\widehat DA_X+\mathcal R(X)\|_2\le\eta ,
$$

则由二次展开，新的真实 Riccati 残差满足

$$
\|\mathcal R(X+\widehat D)\|_2
\le\eta+\|G\|_2\|\widehat D\|_2^2 .
$$

精确情形的新残差为非正矩阵；任意近似线性求解误差都可能破坏这个单侧性，所以不能仅用标量范数界直接沿用精确的单调性证明。若新候选已经认证正定，且新残差范数小于 $Q$ 的正定下界，则仍可据第223章的能量证书证明它的闭合矩阵稳定。

进一步，假定当前 $A_X$ 已认证稳定，令 $\mathcal L_X(D)=A_X^TD+DA_X$，有逆算子界 $\|\mathcal L_X^{-1}\|\le c_X$（由积分公式）。寻找精确根 $X+D$ 相当于

$$
D=\Phi(D)=\mathcal L_X^{-1}(-\mathcal R(X)+DGD).
$$

对对称矩阵的闭球 $\|D\|_2\le h$，若

$$
c_X(\|\mathcal R(X)\|_2+\|G\|_2h^2)\le h,
\qquad 2c_X\|G\|_2h<1,
$$

则 $\Phi$ 将闭球映入自身并严格收缩：两个增量的二次项差范数至多 $2\|G\|_2h\|D_1-D_2\|_2$。由完备性及收缩映射定理，闭球存在唯一固定点，给一个对称 Riccati 根和误差上界 $h$。若还已证 $X\succeq lI$ 且 $h<l$，根严格正定；由其原 Riccati 等式及 $Q\succ0$ 又给闭合矩阵严格稳定。因此这时半径 $h$ 确实认证到唯一稳定根的距离，无须预先给真实根的传播常数。应实际检查小根条件与正定裕量，而不是只凭非线性残差很小就声称已找到所需根支。

## 习题

<div data-mb-exercise="ch224-ex01">

对标量 $A=0,G=Q=1$，从 $X_0=2$ 开始做两次精确 Newton–Kleinman 更新，算出两个新值及对应残差，验证 $X_k$ 单调接近正稳定根。

</div>

<div data-mb-exercise="ch224-ex02">

证明对精确校正 $D_k$，新的 Riccati 残差恰为 $-D_kGD_k$。若 $G$ 为正半定，该矩阵具有何种序关系？

</div>

<div data-mb-exercise="ch224-ex03">

设当前精确 Lyapunov 更新求出的对称矩阵为 $X_+\succ0$，且新残差 $\mathcal R(X_+)\preceq0$。若 $Q\succeq qI$、$X_+\preceq LI$，证明新闭合矩阵具有严格稳定性，并给能量衰减率。

</div>

<div data-mb-exercise="ch224-ex04">

设 $\eta\le10^{-4}$、$\|G\|_2\le2$、$\|\widehat D\|_2\le0.02$。计算不精确 Newton 更新的新原 Riccati 残差界。若新候选已证严格正定且 $Q\succeq0.01I$，是否可以认证稳定性？能否直接认证残差是半负定的？

</div>

<div data-mb-exercise="ch224-ex05">

某当前对称候选具有 $X\succeq0.2I$，其闭合矩阵稳定并已认证 $c_X\le2$，$\|\mathcal R(X)\|_2\le0.001$、$\|G\|_2\le1$。检查 $h=0.003$ 是否满足第224.4节的局部存在条件，并说明这对稳定根误差意味着什么。

</div>

[本章习题解答](SOLUTIONS.md#第二百二十四章)
