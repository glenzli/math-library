# 第一百零四章 有限记忆 BFGS 的统一谱界及 Wolfe 全局收敛

上一章将 L-BFGS 的双循环识别为有限秩更新的隐式矩阵乘积。现在可以利用有限记忆的一个结构优势：虽然每一步可能以不同的尺度重新构造近似 Hessian，但最多只经过固定次曲率更新。在真实 Hessian 具有全局上下界的假设下，这使得逆矩阵与正矩阵的谱都能够得到统一控制，从而每一步下降角的质量都受控。本章推导这些谱界和 Wolfe 线搜索下的全局收敛率，并说明有限记忆为何不自动继承完整 BFGS 对二次型的有限终止性质。

## 104.1 曲率对与尺度的统一控制

设 $f\in C^2(\mathbb R^d)$，$mI\preceq\nabla^2f(x)\preceq LI$ 在全空间成立，$0<m\le L$，令 $\kappa=L/m$。每个实际步 $s\ne0$ 的梯度差是 $y=As$，其中
$$
A=\int_0^1\nabla^2f(x+ts)dt,\qquad mI\preceq A\preceq LI.
$$
所以
$$
s^Ty\ge m\|s\|^2,\quad
m\,s^Ty\le\|y\|^2\le Ls^Ty,\quad
\|y\|\le L\|s\|.
$$
中间两界来自 $mA\preceq A^2\preceq LA$，因 $A$ 对称且其特征值在 $[m,L]$。故从最后一个非零曲率对选择 $\theta=s^Ty/\|y\|^2$ 时，
$$
\frac1L\le\theta\le\frac1m.
$$
没有保存的对时，亦假设 $\theta$ 在该区间（例如固定 $1/L$）。于是每次重建的基础逆近似 $H^{(0)}=\theta I$ 与其逆 $B^{(0)}=\theta^{-1}I$ 都有与真实曲率相同量级的谱界。

## 104.2 固定记忆长度给统一谱包围

对任一次保存对的逆更新
$$
H_+=VHV^T+\rho ss^T,\qquad
V=I-\rho sy^T,\quad \rho=(s^Ty)^{-1}.
$$
利用上一节的曲率界，
$$
\|V\|\le1+\rho\|s\|\|y\|\le1+\kappa,\qquad
\|\rho ss^T\|=\|s\|^2/(s^Ty)\le1/m.
$$
因此记 $Q=(1+\kappa)^2$（$Q>1$），每步谱范数递推
$$
\|H_+\|\le Q\|H\|+1/m .
$$
从 $\|H^{(0)}\|\le1/m$ 出发，最多经 $M$ 次更新给
$$
\|H_k\|\le \frac{C_M}{m},\qquad
C_M=Q^M+\sum_{j=0}^{M-1}Q^j .
$$
当 $M=0$ 时，空和零，$C_0=1$。这是一个上界而非声称实际条件数必指数恶化。

同时由第101章直接 Hessian 更新 $B_+=B-Bss^TB/(s^TBs)+yy^T/(y^Ts)$ 可见，减去项半正定且正定性保留，所以
$$
\|B_+\|=\lambda_{\max}(B_+)
\le\lambda_{\max}(B)+\|y\|^2/(y^Ts)\le\|B\|+L.
$$
从 $\|B^{(0)}\|\le L$ 经至多 $M$ 次，得 $\|B_k\|\le(M+1)L$。由于每个 $B$ 与对应 $H$ 互为逆（第101章证明），得到
$$
\boxed{h_-I\preceq H_k\preceq h_+I,\qquad
h_-=\frac1{(M+1)L},\quad h_+=\frac{C_M}{m}.}
$$
这些常数独立于迭代编号及空间维数。固定有限记忆长度正是把逐步递推转成统一常数的关键；若 $M$ 随时间无界增长，这组界就不再给统一结论。

## 104.3 方向、步长和全局线性收敛

取 $g_k=\nabla f(x_k)\ne0$，$p_k=-H_k g_k$，并令 $\gamma_k=-g_k^Tp_k/(\|g_k\|\|p_k\|)$。由谱界，
$$
-g_k^Tp_k=g_k^T H_k g_k\ge h_-\|g_k\|^2,\qquad
\|p_k\|\le h_+\|g_k\|,
$$
于是 $\gamma_k\ge h_-/h_+=:\gamma_*>0$。第102章的 Wolfe 步长存在性直接适用（同样的全局 Hessian 上下界及下降方向），每次取某个满足 Armijo 与弱 Wolfe 的步长 $0<c_1<c_2<1$。其下降预算给
$$
f(x_k)-f(x_{k+1})\ge\frac{c_1(1-c_2)}{L}\|g_k\|^2\gamma_*^2.
$$
由强凸性 $\|g_k\|^2\ge2m(f(x_k)-f_*)$，故令 $\Delta_k=f(x_k)-f_*$，
$$
\boxed{\Delta_{k+1}\le (1-\vartheta)\Delta_k,\qquad
\vartheta=\frac{2mc_1(1-c_2)}L\left(\frac{h_-}{h_+}\right)^2\in(0,1).}
$$
迭代得到 $\Delta_k\le(1-\vartheta)^k\Delta_0$ 及
$$
\|x_k-x_*\|\le\sqrt{2\Delta_0/m}\,(1-\vartheta)^{k/2}.
$$
提前遇梯度零即到达唯一最优点，因而也满足上界（后续位置可保持不变）。本章的统一谱界使全局收敛论证比完整记忆 BFGS 的角度累计证明更直接，但常数可能十分保守，特别是在大 $\kappa$ 或较大 $M$ 时。它不是实际迭代速度的精确预测，也没有保证在一般强凸问题中达到超线性率。

也可用 Armijo 回溯而非 Wolfe：由于谱界保证 $-g^Tp/\|p\|^2\ge h_-/h_+^2$，由 $L$-平滑下降引理，任意 $\alpha\le 2(1-c_1)h_-/(L h_+^2)$ 都满足 Armijo。若每次从固定初始试步 $\bar\alpha>0$、按固定比例 $0<\beta<1$ 缩小，则接受步长至少为
$$
\alpha_{\min}=\min\left(\bar\alpha,\frac{2\beta(1-c_1)h_-}{Lh_+^2}\right)>0.
$$
由于全局强凸已独立给出每个实际非零曲率对的正性，这时即使不检查 Wolfe 也能重建正定矩阵，并由 Armijo 和 $-g^Tp\ge h_-\|g\|^2$ 得 $\Delta_{k+1}\le(1-2m c_1\alpha_{\min}h_-)\Delta_k$（若需显式确保系数在 $(0,1)$，可进一步取 $\alpha_{\min}$ 与 $1/(4mc_1h_-)$ 的较小者）。所以在这些较强的全局曲率假设下，固定记忆算法具有另一条可实现的线性收敛路线。

## 104.4 有限记忆与有限终止的区别

完整 BFGS 在第101章对正定二次与精确线搜索的证明依赖所有过去割线同时被保留。L-BFGS 的每次重建只保证最后一对逆割线，尽管某些历史对的性质可能特殊地保留，不能简单搬用那个归纳证明为有限记忆 L-BFGS 断言普遍有限终止。

一个简单的边界例是记忆长度 $M=0$ 的标量基础矩阵。每步方向 $p=-\theta_k g$ 与负梯度同向，精确线搜索后实际位移即最速下降的位移。取 $f(x)=\frac12(x_1^2+2x_2^2)$ 且初始两坐标均非零。对梯度 $g=(x_1,2x_2)$，同方向的有效步长为
$$
\widetilde\alpha=\frac{g_1^2+g_2^2}{g_1^2+2g_2^2}\in(1/2,1).
$$
更新坐标为 $x_{1,+}=(1-\widetilde\alpha)x_1$、$x_{2,+}=(1-2\widetilde\alpha)x_2$。由于两因子均非零，两坐标永远非零，所以没有有限步到达最优点。这个例子已经表明“有限记忆定义加精确线搜索”本身不能一概给出有限终止；这里并没有声称每个正记忆长度、每种基础尺度或特定二次问题都不可能有限终止。对一般问题，上一节的全局收敛上界与梯度事后误差证书则仍然有效。

## 习题

<div data-mb-exercise="ch104-ex01">

证明真实曲率对的三个统一界以及常用基础尺度 $\theta=s^Ty/\|y\|^2$ 的范围。

</div>
<div data-mb-exercise="ch104-ex02">

利用有限次逆更新和直接 Hessian 更新推出 $H_k$ 的统一上下谱界。明确使用固定记忆长度的步骤。

</div>
<div data-mb-exercise="ch104-ex03">

由谱界求下降角余弦的统一下界，并结合 Wolfe 条件证明目标误差及距离的全局线性率。

</div>
<div data-mb-exercise="ch104-ex04">

推导只使用 Armijo 固定比例回溯的接受步长下界，并说明为什么在当前强凸条件下它仍产生合格曲率对。

</div>
<div data-mb-exercise="ch104-ex05">

当 $M=0$，证明对二次型 $f=(x_1^2+2x_2^2)/2$ 且初始两个坐标非零，精确线搜索的有限记忆法不能在有限步达到解。

</div>

[本章习题解答](SOLUTIONS.md#第一百零四章)
