# 第四十八章　等谱中点步何时还是 Poisson 映射，怎样从一对共轭矩阵变量严格推导

上一章证明了一种隐式矩阵中点关系的精确相似性。这保证特征多项式完全不变，却不能仅凭相似性断言数值流也保持原有 Poisson 括号。某些交换子方程还具有 Hamilton 结构：其向量场由矩阵上的迹梯度给出，并在相似轨道上具有辛形式。本章在抽象实矩阵空间中引入一组普通正则共轭坐标，从其精确中点步进行约化，证明上一章格式在这种 Hamilton 条件下确实是 Poisson 映射，再说明相似轨道上的辛性与普通 Hamilton 函数的能量保持并不是同一个性质。

## 48.1 迹配对和 Lie–Poisson 括号

对实矩阵空间 $\mathcal M$ 上光滑函数 $H$，定义其迹配对梯度 $B_H(W)$ 满足

$$
 dH(W)[V]=\operatorname{tr}(B_H(W)V),\qquad V\in\mathcal M.
 \tag{48.1}
$$

双线性迹配对非退化，所以梯度唯一。注意这里不像 Frobenius 内积那样在第一个因子上加转置。定义括号

$$
 \{F,H\}(W)=\operatorname{tr}(W[B_F(W),B_H(W)]).
 \tag{48.2}
$$

这是矩阵 Lie 代数的 Lie–Poisson 括号。它的反对称性和 Leibniz 公式来自交换子及微分乘积公式；下面将从一个普通正则 Poisson 空间严格验证 Jacobi 恒等式。由迹的循环性质，

$$
 dF(W)[[B_H(W),W]]
 =\operatorname{tr}(W[B_F(W),B_H(W)]).
$$

故按 $\dot F=\{F,H\}$ 的约定，Hamilton 方程正为

$$
 \dot W=[B_H(W),W].
 \tag{48.3}
$$

上一章的任意矩阵函数 $B$ 只有在这里确实由某个 $H$ 的迹梯度给出时，下面的 Poisson 结论才适用。

## 48.2 正则矩阵空间的 Poisson 约化

取正则坐标 $(Q,P)\in\mathcal M\times\mathcal M$，令它们的各条目构成共轭坐标，正则括号为

$$
 \{f,g\}_{\rm can}
 =\sum_{\alpha,i}
 \left(\frac{\partial f}{\partial Q_{\alpha i}}
       \frac{\partial g}{\partial P_{\alpha i}}
 -\frac{\partial f}{\partial P_{\alpha i}}
       \frac{\partial g}{\partial Q_{\alpha i}}\right).
$$

定义 $\mathcal J(Q,P)=Q^T P=W$。该映射满射，因为任意矩阵 $W$ 都可取 $Q=I,P=W$ 实现。

**引理 48.1（迹 Poisson 括号的正则来源）。** 任意 $F,G:\mathcal M\to\mathbb R$ 有

$$
 \{F\circ\mathcal J,G\circ\mathcal J\}_{\rm can}
 =\{F,G\}\circ\mathcal J .
 \tag{48.4}
$$

因此 (48.2) 满足 Jacobi 恒等式，并且 $\mathcal J$ 是 Poisson 映射。

**证明。** 计算两个矩阵分量函数 $W_{ij}=\sum_\alpha Q_{\alpha i}P_{\alpha j}$，

$$
 \{W_{ij},W_{kl}\}_{\rm can}
 =\delta_{il}W_{kj}-\delta_{jk}W_{il}.
 \tag{48.5}
$$

确实，第一项偏导乘积给 $\delta_{il}\sum_\alpha Q_{\alpha k}P_{\alpha j}$，第二项给 $\delta_{jk}\sum_\alpha Q_{\alpha i}P_{\alpha l}$。另一方面第 $(i,j)$ 个条目函数的迹梯度为矩阵单位 $E_{ji}$，代入 (48.2)，交换子是 $[E_{ji},E_{lk}]=\delta_{il}E_{jk}-\delta_{jk}E_{li}$，取迹得相同 (48.5)。任意光滑函数由链式法则展开条目偏导，(48.4) 成立。对三个函数的 Jacobi 表达式作 $\mathcal J$ 拉回，利用 (48.4) 两次变为正则括号的 Jacobi 表达式，恒为零；满射性迫使原表达式在 $\mathcal M$ 上恒零。证毕。

这个证明不要求 $Q,P$ 可逆，因此连奇异矩阵在内的整个 $\mathcal M$ 都在约化的范围。

## 48.3 正则中点步如何生成等谱矩阵步

定义共轭空间的 Hamilton 函数

$$
 \mathcal H(Q,P)=H(Q^TP).
$$

由 (48.1) 求变分，

$$
 d\mathcal H=\operatorname{tr}\bigl(B_H(W)((dQ)^TP+Q^TdP)\bigr).
$$

Frobenius 梯度为 $\nabla_Q\mathcal H=P B_H(W)$、$\nabla_P\mathcal H=Q B_H(W)^T$。正则 Hamilton 方程因此为

$$
 \dot Q=Q B_H(Q^TP)^T,\qquad
 \dot P=-P B_H(Q^TP).
 \tag{48.6}
$$

直接对 $W=Q^TP$ 求导得到 (48.3)。对 (48.6) 作普通隐式中点法。设 $\widetilde Q=(Q_0+Q_1)/2$、$\widetilde P=(P_0+P_1)/2$，定义 $Z=\widetilde Q^T\widetilde P$、$D=B_H(Z)$，则两端变量满足

$$
 \begin{array}{ll}
 Q_0=\widetilde Q(I-\frac h2 D^T),&
 P_0=\widetilde P(I+\frac h2 D),\\
 Q_1=\widetilde Q(I+\frac h2 D^T),&
 P_1=\widetilde P(I-\frac h2 D).
 \end{array}
 \tag{48.7}
$$

把每行的 $Q$ 转置再与相应 $P$ 相乘，立刻得到上一章的两端关系：

$$
 W_0=(I-\tfrac h2D)Z(I+\tfrac h2D),\qquad
 W_1=(I+\tfrac h2D)Z(I-\tfrac h2D).
 \tag{48.8}
$$

所以所谓「辅助中点」$Z$ 实际是正则共轭变量的中点先分别求出、再经过非线性映射 $Q^TP$ 的结果，并不等于两个 $W$ 的算术中点。

按局部唯一分支记共轭空间的正则中点步为 $\Theta_h$，上一章的矩阵等谱步为 $\Psi_h$。因为 (48.8) 满足原隐式方程，而中间变量接近初值，故局部分支唯一性给

$$
 \mathcal J\circ\Theta_h=\Psi_h\circ\mathcal J .
 \tag{48.9}
$$

这在每个选定共轭变量邻域及对应的矩阵邻域内成立。对任意固定 $W$ 可选择 $Q=I,P=W$ 的代表，并在其邻域采用足够小步长；不必声称有一个同时适用于所有无界矩阵的统一步长。

**定理 48.2（等谱中点的 Poisson 性质）。** 若 $B=B_H$ 是迹梯度，则 $\Psi_h$ 在上述局部分支上保持 (48.2) 的 Poisson 括号，即

$$
 \{F\circ\Psi_h,G\circ\Psi_h\}
 =\{F,G\}\circ\Psi_h .
 \tag{48.10}
$$

**证明。** 正则中点法为辛映射（前章一般辛 Runge–Kutta 条件在一阶段 $a_{11}=1/2,b_1=1$ 时成立），因而保持正则 Poisson 括号。利用引理 48.1 的 Poisson 性质与 (48.9)，

$$
 \begin{aligned}
 \{F\circ\Psi_h,G\circ\Psi_h\}\circ\mathcal J
 &=\{F\circ\Psi_h\circ\mathcal J,G\circ\Psi_h\circ\mathcal J\}_{\rm can}\\
 &=\{F\circ\mathcal J\circ\Theta_h,G\circ\mathcal J\circ\Theta_h\}_{\rm can}\\
 &=\{F\circ\mathcal J,G\circ\mathcal J\}_{\rm can}\circ\Theta_h\\
 &=\{F,G\}\circ\mathcal J\circ\Theta_h=\{F,G\}\circ\Psi_h\circ\mathcal J.
 \end{aligned}
$$

在任一矩阵点选择 $Q=I,P=W$ 的共轭代表检验此等式，得到原矩阵点处的 (48.10)。证毕。

这个结论是已知正则辛步经过精确可约化的半共轭关系得到的，而不是只检查了某几个谱不变量。一个一般具有相同谱保持性质的相似更新，并不必然是 Lie–Poisson 映射。

## 48.4 相似轨道上的辛形式

固定矩阵 $W_*$，相似轨道为 $\mathcal O=\{S W_* S^{-1}:S\in GL_d(\mathbb R)\}$。其切空间为 $\{[X,W]:X\in\mathcal M\}$，因为相似作用的微分即此交换子。这一轨道在其齐性空间光滑结构下具有辛形式

$$
 \omega_W([X,W],[Y,W])=\operatorname{tr}(W[X,Y]).
 \tag{48.11}
$$

这是与迹配对约定一致的 Kirillov–Kostant–Souriau 型。先说明其定义良好：若 $X$ 改成 $X+K$ 且 $[K,W]=0$，额外交叉项 $\operatorname{tr}(W[K,Y])=\operatorname{tr}([W,K]Y)=0$，另一变量同理。反对称性显然。若 $[X,W]$ 与所有 $[Y,W]$ 的 $\omega$ 配对为零，则 $\operatorname{tr}([W,X]Y)=0$ 对所有 $Y$ 成立，迹配对非退化推出 $[W,X]=0$，所以辛形式非退化。

验证闭性时，令 $X^\#(W)=[X,W]$。用向量场括号的通常约定，$[X^\#,Y^\#]=-[X,Y]^\#$，从两线性向量场的导数即可核对。又

$$
 X^\#\bigl(\omega(Y^\#,Z^\#)\bigr)
 =\operatorname{tr}([X,W][Y,Z])
 =\operatorname{tr}(W[[Y,Z],X]).
$$

代入外微分公式的循环求和，导数项和括号项分别都由交换子的 Jacobi 恒等式为零。故 $\omega$ 闭而非退化。这是一个几何叶上的辛形式，不是在整个矩阵空间上强行给 Poisson 张量取逆。

对任意 $H$，(48.11) 中令 $X=B_H(W)$，得

$$
 \omega_W([B_H(W),W],[Y,W])
 =\operatorname{tr}(W[B_H(W),Y])=dH(W)[[Y,W]].
$$

因所有 $[Y,W]$ 张成切空间，(48.3) 恰是这个辛形式下满足 $\iota_{X_H}\omega=dH$ 的 Hamilton 向量场。

**推论 48.3（等谱步在相似叶上的辛性）。** 在前面 Hamilton 假设下，$\Psi_h$ 将相似轨道局部映入自身，且在轨道上是局部辛映射。

**证明。** 由上一章 (47.5) 的精确相似，点始终留在原轨道；由精确反步 (47.8)，限制映射是局部可逆。对于固定目标函数 $F$，Poisson 性 (48.10) 和链式法则给

$$
 D\Psi_h(W)\,X_{F\circ\Psi_h}(W)=X_F(\Psi_h(W)).
$$

例如将两边与任意函数 $G$ 的微分配对，由 $\{G\circ\Psi_h,F\circ\Psi_h\}=\{G,F\}\circ\Psi_h$ 即可验证。任一点的所有此类 Hamilton 向量张成轨道切空间：$F$ 可取任意迹线性函数，其迹梯度为任意 $X$。故对任意轨道切向 $V=X_{F\circ\Psi_h}(W)$ 与任意切向 $U$，

$$
 \begin{aligned}
 \omega_{\Psi_h(W)}(D\Psi_h\,V,D\Psi_h\,U)
 &=dF(\Psi_h(W))[D\Psi_h\,U]\\
 &=d(F\circ\Psi_h)(W)[U]
 =\omega_W(V,U).
 \end{aligned}
$$

任意 $V$ 均能这样选取，因为 $D\Psi_h$ 在轨道切空间可逆且目标的 Hamilton 向量张成其切空间。故限制步保持 $\omega$。证毕。

## 48.5 Poisson 且等谱，也未必精确保 Hamilton 函数

沿连续 Hamilton Lax 方程，$dH/dt=\operatorname{tr}(B_H[B_H,W])=0$，所以能量函数 $H$ 连续守恒。但中点离散的精确 Poisson 性与等谱性仍不意味着 $H$ 的精确守恒。

考虑一个纯代数的二阶矩阵例子，$W=(w_{ij})$，令

$$
 H(W)=w_{12}^2w_{21},\qquad
 B_H(W)=\begin{pmatrix}0&w_{12}^2\\2w_{12}w_{21}&0\end{pmatrix}.
$$

为给出一步确切示例，先将辅助矩阵选为

$$
 Z=\begin{pmatrix}1&1\\1&0\end{pmatrix},
 \qquad D=B_H(Z)=\begin{pmatrix}0&1\\2&0\end{pmatrix}.
$$

由 (48.8) 反向定义当前状态和一步后的状态。只要 $|h|$ 小，两状态靠近 $Z$，此 $Z$ 就是规定的局部唯一分支。矩阵乘法给它们的两个非对角条目：

$$
 \begin{array}{c|cc}
 & w_{12}&w_{21}\\ \hline
 W_0&1+h/2-h^2/4&1-h-h^2\\
 W_1&1-h/2-h^2/4&1+h-h^2
 \end{array}
$$

因此

$$
 \begin{aligned}
 H(W_1)-H(W_0)
 &=(1-h/2-h^2/4)^2(1+h-h^2)\\
 &\quad-(1+h/2-h^2/4)^2(1-h-h^2)\\
 &=2h^3-\frac38 h^5 .
 \end{aligned}
\tag{48.12}
$$

该差在任意足够小的非零步长下非零。但按定理此步是 Poisson 映射，且有 Cayley 相似，特征多项式、迹及行列式严格不变。故这一反例明确区分了三种性质：谱不变量、叶上辛结构与非谱 Hamilton 函数的数值保持。这里以预选辅助矩阵构造一族小步长初值已足以否定「对任意输入能量精确保守」的普遍命题，因为这类命题尤其必须在这些实际局部分支上成立。

## 习题

<div data-mb-exercise="ch48-ex01">

**练习 48.1。** 对 $2\times2$ 矩阵 $W$，用 (48.5) 算出 $\{w_{12},w_{21}\}$、$\{w_{11},w_{12}\}$，并用迹括号直接核对结果。

</div>

<div data-mb-exercise="ch48-ex02">

**练习 48.2。** 令 $F(W)=\operatorname{tr}(W^2)$。求其迹梯度并证明对任意 $H$ 都有 $\{F,H\}=0$；说明这是 Lie–Poisson 空间中的 Casimir 不变量。

</div>

<div data-mb-exercise="ch48-ex03">

**练习 48.3。** 若 $H(W)=\operatorname{tr}(DW)$，其中 $D$ 为固定矩阵，显式写出共轭空间中点的 $Q_1,P_1$（以 $Q_0,P_0$ 表示），并由它们计算 $W_1$，核对 Cayley 相似。

</div>

<div data-mb-exercise="ch48-ex04">

**练习 48.4。** 在全体 $2\times2$ 实矩阵中取 $W=\operatorname{diag}(\lambda_1,\lambda_2)$ 且 $\lambda_1\ne\lambda_2$。用矩阵单位给出相似轨道切空间的两组基向量，计算 (48.11) 在其上的矩阵并核对非退化。

</div>

<div data-mb-exercise="ch48-ex05">

**练习 48.5。** 对 48.5 节反例，直接计算 $W_0,W_1$ 的迹和行列式，再核对 Hamilton 函数差的三次首项。这三份数的行为为什么不矛盾？

</div>

[查看本章题解](SOLUTIONS.md#第四十八章)
