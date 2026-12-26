# 第四十一章　看到当前模式后，怎样求能稳定的反馈

若不同模式下的控制方向恰好相反，一条始终使用的反馈可能在一个模式里纠正偏差，却在另一个模式里把偏差推得更远。若行动前可以看见当前模式，就能给每个模式选一条反馈。需要核验的是这些反馈接在同一条随机轨迹上以后，跨模式的条件平均能量是否衰减。下一时刻的能量要用可能到达的几种模式重新计量，因此各模式的能量矩阵需要一起确定。

## 41.1 均方稳定与耦合 Lyapunov 不等式

沿用上一章的条件转移约定。设状态 $x_k\in\mathbb R^n$、控制 $u_k\in\mathbb R^d$，$n,d\ge1$。行动时已知 $x_k$ 与出发模式 $\theta_k$，下一模式尚未抽取。实矩阵 $A_i\in\mathbb R^{n\times n}$、$B_i\in\mathbb R^{n\times d}$ 给出无扰动更新

$$
x_{k+1}=A_{\theta_k}x_k+B_{\theta_k}u_k,\qquad
u_k=K_{\theta_k}x_k,\qquad K_i\in\mathbb R^{d\times n}.
$$

闭环在出发模式 $i$ 的矩阵记为 $C_i=A_i+B_iK_i$。模式的转移概率给定 $\mathcal F_k$ 仍是 $p_{\theta_k j}$，与控制无关。

**定理 41.1（给定反馈的耦合证书）。** 闭环从所有确定模式和状态出发一致均方指数稳定，当且仅当存在一组实对称正定 $P_i$ 使

$$
P_i-C_i^{\mathsf T}\left(\sum_j p_{ij}P_j\right)C_i\succ0
\qquad\text{对每个 }i.
$$

此时也可以选取使每个左端恰为 $I_n$ 的一组 $P_i$。

**证明。** 先设这些不等式成立。令 $V_k=x_k^{\mathsf T}P_{\theta_k}x_k$。给定 $\mathcal F_k$，当 $\theta_k=i$ 时，$x_{k+1}=C_i x_k$ 已定，只有用哪张尺还取决于 $\theta_{k+1}$。故

$$
\mathbb E[V_{k+1}\mid\mathcal F_k]
 =x_k^{\mathsf T}C_i^{\mathsf T}\left(\sum_jp_{ij}P_j\right) C_i x_k .
$$

取 $a>0,b>0$ 使 $aI_n\preceq P_i\preceq bI_n$ 对所有 $i$ 成立，并取 $q>0$ 使每个不等式的矩阵左端都至少为 $qI_n$。那么条件期望至多为 $V_k-q|x_k|^2\le (1-q/b)V_k$。可以用 $r=\max\{1/2,1-q/b\}$，使它一定在 $(0,1)$ 中并保留上界。反复取期望得 $\mathbb E|x_k|^2\le(b/a)r^k\mathbb E|x_0|^2$，不仅适用于确定初值，也适用于任意满足条件转移假设的平方可积初值。

反过来，固定初始模式 $i$，用 $\mathbb E_i$ 表示从该模式出发的模式链期望。令 $\Phi_0=I_n$、$\Phi_k=C_{\theta_{k-1}}\cdots C_{\theta_0}$。条件转移式给出任意模式路径的概率为沿边概率的乘积，因此 $\Phi_k$ 的这一分布与确定初始向量无关。对任意 $v$，均方界给 $\mathbb E_i|\Phi_kv|^2\le Cr^k|v|^2$，等价于

$$
0\preceq\mathbb E_i[\Phi_k^{\mathsf T}\Phi_k]\preceq Cr^k I_n.
$$

取 $P_i=\sum_{k=0}^{\infty}\mathbb E_i[\Phi_k^{\mathsf T}\Phi_k]$，级数在矩阵范数下绝对收敛，首项为 $I_n$，故 $P_i\succ0$。从 $k=1$ 起的各项先提取第一步的 $C_i$，再按到达模式 $j$ 求和，剩余的乘积由从模式 $j$ 出发的链给定。把级数相加得到 $P_i=I_n+C_i^{\mathsf T}(\sum_jp_{ij}P_j)C_i$，即所称的等式。

若矩阵差仅是半正定，上述正速率的证明就没有统一的正 $q$。例如每个 $C_i=I_n$、$P_i=I_n$ 时，条件平均能量恰保持，所有非零初态的长度也恒定。

## 41.2 从能量不等式到可求的块矩阵

定理 41.1 的不等式同时含有 $K_i$ 和 $P_j$。若将它们都当未知量，三者交错相乘。改用逆能量矩阵与加权增益，可把各项写成未知矩阵的线性式。

**定理 41.2（模式可见时的线性矩阵不等式）。** 记 $J_i=\{j:p_{ij}>0\}$。存在使闭环一致均方指数稳定的模式反馈 $K_i$，当且仅当存在实对称正定 $X_i\in\mathbb R^{n\times n}$ 和实矩阵 $Y_i\in\mathbb R^{d\times n}$，使对每个 $i$ 有

$$
\begin{pmatrix}X_i&L_i^{\mathsf T}\\L_i&D_i\end{pmatrix}\succ0,\qquad
D_i=\operatorname{diag}_{j\in J_i}(p_{ij}X_j),\qquad
L_i=\operatorname{col}_{j\in J_i}\bigl(p_{ij}(A_iX_i+B_iY_i)\bigr).
$$

这里 $\operatorname{diag}$ 把列出的块排成块对角矩阵，$\operatorname{col}$ 将列出的矩阵纵向堆叠。$J_i$ 非空，因为每行概率和为一。可从任一可行解恢复 $P_i=X_i^{-1}$ 和 $K_i=Y_iX_i^{-1}$。

**证明。** 先从反馈及定理 41.1 的证书出发，令 $X_i=P_i^{-1}$、$Y_i=K_iX_i$。对第 $i$ 条严格能量不等式左右乘 $X_i$，正定性保持。由于 $X_iP_iX_i=X_i$ 且 $C_iX_i=A_iX_i+B_iY_i$，所得式子为

$$
X_i-(A_iX_i+B_iY_i)^{\mathsf T}
       \left(\sum_{j\in J_i}p_{ij}X_j^{-1}\right)
       (A_iX_i+B_iY_i)\succ0 .
$$

各 $p_{ij}>0$ 的块使 $D_i\succ0$，且 $L_i^{\mathsf T}D_i^{-1}L_i$ 恰等于此式的第二项，因为两边各有一个 $p_{ij}$，中间的逆块含一个 $1/p_{ij}$。块矩阵的二次型在向量 $(z,w)$ 上等于

$$
z^{\mathsf T}(X_i-L_i^{\mathsf T}D_i^{-1}L_i)z
 +(w+D_i^{-1}L_i z)^{\mathsf T}D_i(w+D_i^{-1}L_i z).
$$

因此严格块不等式与 $X_i-L_i^{\mathsf T}D_i^{-1}L_i\succ0$ 等价。反向，从可行的 $X_i,Y_i$ 定义 $P_i,K_i$，仍有 $A_iX_i+B_iY_i=C_iX_i$。再以 $X_i^{-1}$ 对该严格不等式作合同变换，便原样恢复定理 41.1 的不等式，因而所得反馈确实稳定。零概率边未进入求和，略去它们也使底块逆矩阵良定义。

考虑一维两状态，每次独立以等概率选择模式，取 $A_1=A_2=2$、$B_1=1,B_2=-1$。模式可见时选 $K_1=-3/2,K_2=3/2$，两种闭环因子都变为 $1/2$。变量 $X_1=X_2=1,Y_1=-3/2,Y_2=3/2$ 给两条相同的块矩阵

$$
\begin{pmatrix}1&1/4&1/4\\1/4&1/2&0\\1/4&0&1/2\end{pmatrix},
$$

其底块正定，Schur 补为 $3/4$。若使用同一个常数增益 $K$，且从确定的非零初态和等概率初始模式起步，每一步的平方能量乘数为 $\bigl((2+K)^2+(2-K)^2\bigr)/2=4+K^2$，若两种确定初始模式都能衰减，它们的等概率混合也应衰减，故任一这样的共同增益均不能稳定系统。

## 41.3 用同一组矩阵读取受扰时的能量

在反馈后加上第四十章的扰动，仍假定给定 $\mathcal G_k$ 的扰动均值为零且给定跳变边的二阶矩为 $Q_{ij}$。若闭环均方稳定，且 $D(k)\to D_*$，定理 40.2 对 $A_i=C_i$ 给出极限二阶矩 $X_*$。现在取定理 41.1 中矩阵差等于 $I_n$ 的那一组 $P_i$。对固定点式的第 $j$ 块左乘 $P_j$ 后取迹，再将 $j$ 求和。利用迹的循环换位，有

$$
\begin{aligned}
\sum_j\operatorname{tr}(P_jD_{*,j})
&=\sum_i \operatorname{tr}\!\left[
 \bigl(P_i-C_i^{\mathsf T}(\sum_jp_{ij}P_j)C_i\bigr)X_{*,i}\right]\\
&=\sum_i\operatorname{tr}X_{*,i}.
\end{aligned}
$$

所以稳态平均平方能量可由扰动注入与齐次能量矩阵求得。第四十章的例子中，$D_*=(0,1)$，等式版能量矩阵为 $(P_1,P_2)=(68/43,196/43)$。代入即得 $196/43$，与直接求解稳态矩一致。

## 习题

<div data-mb-exercise="ch41-ex01">

**习题 41.1。** 用 40.3 节的 $a_i$ 和模式转移矩阵，求满足定理 41.1 等式，即两条矩阵差都等于 $1$ 的 $P_1,P_2$。在 $D_*=(0,1)$ 时，用 41.3 节的迹式核对稳态平均平方能量。

</div>

<div data-mb-exercise="ch41-ex02">

**习题 41.2。** 沿用 41.2 节的 $A_1=A_2=2,B_1=1,B_2=-1$。若各时刻的模式独立，概率改为 $(3/4,1/4)$ 且从这一律起步，求任意共同常数增益 $K$ 的平方能量乘数及其最小值。再给出一对可见模式反馈使闭环稳定。

</div>

<div data-mb-exercise="ch41-ex03">

**习题 41.3。** 两模式必定轮换，$A_1=2,A_2=1/4$，两模式都没有可用控制，即 $B_1=B_2=0$。取 $P_1=5,P_2=1$ 并核对严格 Lyapunov 不等式；再用相应的 $X_i$ 和 $Y_i=0$ 写出两条块矩阵并核对正定性。指出若在块矩阵里原样保留零概率边会发生什么。

</div>

<div data-mb-exercise="ch41-ex04">

**习题 41.4。** 两模式都吸收，标量闭环矩阵分别为 $C_1=2$、$C_2=1/2$。令 $P_1=0,P_2=1$，核对两个矩阵差都是半正定的。找出一个初值说明为何这样不能替代定理 41.1 的正定要求。

</div>

<div data-mb-exercise="ch41-ex05">

**习题 41.5。** 单模式取 $A=\operatorname{diag}(2,1/2)$，$B=(1,0)^{\mathsf T}$。试用 $X=I_2$ 与 $Y=(-3/2,0)$ 验证块不等式并恢复反馈。若改成 $B=(0,1)^{\mathsf T}$，说明为何任何状态反馈都不能使系统满足同一个均方稳定要求。

</div>
