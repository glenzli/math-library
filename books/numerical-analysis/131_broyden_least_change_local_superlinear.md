# 第一百三十一章 Broyden 最小改变量割线更新与局部超线性收敛

前两章把 Anderson 加速理解为多方向割线及残差最小化。本章转向求解非线性方程 $F(x)=0$ 的单割线拟 Newton 方法。Broyden 更新通过使近似 Jacobian 的 Frobenius 改变量最小来保存新割线信息。它并不保证矩阵在所有方向上趋于精确 Jacobian，但可证明沿实际迭代方向的误差趋零，足以得到超线性收敛。

## 131.1 最小改变量的秩一更新

设 $F:\mathbb R^d\to\mathbb R^d$ 在当前附近可微，当前近似 Jacobian 为 $B_k$，迭代

$$
B_k s_k=-F(x_k),\qquad x_{k+1}=x_k+s_k,\qquad
y_k=F(x_{k+1})-F(x_k).
$$

若已到达根则停止；否则在 $B_k$ 可逆时 $s_k\ne0$。要求下一矩阵满足新割线方程 $B_{k+1}s_k=y_k$，同时尽量少改动原矩阵，具体取

$$
\min_{B:\,Bs_k=y_k}\|B-B_k\|_F^2.
$$

令 $q=y_k-B_ks_k$、$s=s_k$，则任何可行改变量 $D=B-B_k$ 满足 $Ds=q$。定义 $P_s=ss^\mathsf T/\|s\|^2$，于是

$$
D=\frac{qs^\mathsf T}{\|s\|^2}+D(I-P_s).
$$

前一矩阵在右侧仅作用于 $s$ 的投影，后一矩阵仅作用于其正交补，所以二者在 Frobenius 内积中正交。故唯一极小点令后一项等于零，得到称为 good Broyden 的 Jacobian 更新

$$
\boxed{B_{k+1}=B_k+\frac{(y_k-B_k s_k)s_k^\mathsf T}{\|s_k\|^2}.}
$$

这是一条精确的最小改变量结论。这种更新只要求新割线，不要求保留所有旧割线：一般情况下下一步的秩一改变量会作用于非正交的旧方向。

若已保存 $H_k=B_k^{-1}$，在新矩阵可逆的条件下可由 Sherman–Morrison 公式得到逆更新。设 $q=y_k-B_ks_k$，更新写成 $B_k+qs_k^\mathsf T/\|s_k\|^2$。逆公式的分母为 $1+s_k^\mathsf TH_kq/\|s_k\|^2=s_k^\mathsf TH_ky_k/\|s_k\|^2$，因此

$$
H_{k+1}=H_k+\frac{(s_k-H_ky_k)s_k^\mathsf T H_k}{s_k^\mathsf T H_ky_k}.
$$

若该分母为零，则 $B_{k+1}$ 奇异：例如 Sherman–Morrison 的核条件为 $1+v^\mathsf T B_k^{-1}q=0$，这时 $B_k^{-1}q\ne0$ 并被更新后的矩阵送为零。局部收敛定理将保证足够近的初始值使此问题不发生，而非宣称任意初始矩阵均安全。

## 131.2 精确平方误差账本

设 $x_*$ 为根，$J=F'(x_*)$ 可逆。记

$$
e_k=x_k-x_*,\quad E_k=B_k-J,\quad
\eta_k=y_k-Js_k .
$$

将更新重写为

$$
E_{k+1}=E_k(I-P_{s_k})+\frac{\eta_k s_k^\mathsf T}{\|s_k\|^2}.
$$

两矩阵依旧在 Frobenius 内积中正交，且 $E_kP_{s_k}=E_ks_k s_k^\mathsf T/\|s_k\|^2$。故有精确恒等式

$$
\boxed{\|E_{k+1}\|_F^2
=\|E_k\|_F^2-\frac{\|E_k s_k\|^2}{\|s_k\|^2}
+\frac{\|\eta_k\|^2}{\|s_k\|^2}.}
$$

这是核心：每次去掉沿本步方向的近似矩阵误差，同时引入其真实非线性割线偏差。

若 $F'$ 在含 $x_*,x_k,x_{k+1}$ 的凸邻域内具有算子范数 Lipschitz 常数 $L$，则由积分 Jacobian 公式

$$
\eta_k=\int_0^1[F'(x_k+ts_k)-J]s_k\,dt,
$$

可知 $\|\eta_k\|/\|s_k\|\le L\max(\|e_k\|,\|e_{k+1}\|)$，因为线段上到根的距离不超过两个端点距离较大值。另有

$$
\|F(x_k)-Je_k\|\le (L/2)\|e_k\|^2.
$$

从平方账本也可推出较粗的“有界劣化”估计
$\|E_{k+1}\|_F\le\|E_k\|_F+L\max(\|e_k\|,\|e_{k+1}\|)$。

## 131.3 充分小邻域内的线性收敛及矩阵可逆性

假设 $F$ 在闭球 $\overline B(x_*,R_0)$ 的邻域可微，$F'$ 在此球上满足上述 Lipschitz 条件。令 $\beta=\|J^{-1}\|_{\mathrm{op}}>0$，$\gamma=1/(4\beta)$。取 $0<R\le R_0$ 使 $\beta LR\le1/16$，若 $L=0$ 则不另加此约束。假设

$$
\|e_0\|\le R,\qquad \|E_0\|_F\le\gamma/2 .
$$

证明算法每一步（未有限终止时）可逆，且

$$
\|e_{k+1}\|\le\tfrac12\|e_k\|,\qquad
\|E_k\|_F\le\gamma.
$$

归纳时若 $\|E_k\|_F\le\gamma$，则 $\|J^{-1}E_k\|_{\mathrm{op}}\le1/4$，由 Neumann 级数 $B_k=J(I+J^{-1}E_k)$ 可逆，且 $\|B_k^{-1}\|\le4\beta/3$。误差递推为

$$
e_{k+1}=B_k^{-1}(B_ke_k-F(x_k))
=B_k^{-1}(E_ke_k+Je_k-F(x_k)).
$$

所以

$$
\|e_{k+1}\|
\le\frac{4\beta}3(\gamma+LR/2)\|e_k\|
\le\frac38\|e_k\|\le\tfrac12\|e_k\|.
$$

这保证新点仍在球中，因而第2节割线偏差估计也适用。用已建立的逐步线性速率及有界劣化式，到第 $k+1$ 步有

$$
\|E_{k+1}\|_F
\le\|E_0\|_F+L\sum_{j=0}^k\|e_j\|
\le\gamma/2+2LR\le\gamma .
$$

于是完成归纳。若某步 $s_k=0$，由可逆系统知 $F(x_k)=0$；上述计算给 $e_{k+1}=e_k$ 且 $\|e_{k+1}\|\le\|e_k\|/2$，所以 $e_k=0$，实际达到指定根。否则序列收敛到 $x_*$，矩阵始终位于可逆邻域。该论证不是全局收敛结论，它明确要求初始点与近似 Jacobian 同时足够近。

## 131.4 沿步长误差趋零与超线性

假设迭代无限进行且未精确到达根。由第3节，$\sum_k\|e_k\|^2<\infty$。将第2节平方误差账本从 $k=0$ 累加到 $N$，并丢掉最终非负平方范数，得

$$
\sum_{k=0}^N\frac{\|E_k s_k\|^2}{\|s_k\|^2}
\le\|E_0\|_F^2+\sum_{k=0}^N L^2\|e_k\|^2.
$$

右端对 $N$ 一致有界，故

$$
\boxed{\frac{\|(B_k-J)s_k\|}{\|s_k\|}\longrightarrow0.}
$$

这是沿实际步长的 Dennis–Moré 型方向条件，不声称 $B_k\to J$ 在算子范数中成立。

再由精确方程 $B_ks_k=-F(x_k)$，有恒等式
$Je_{k+1}=Je_k-F(x_k)-E_k s_k$。于是

$$
\frac{\|e_{k+1}\|}{\|e_k\|}
\le\beta\left(\frac L2\|e_k\|+
\frac{\|E_k s_k\|}{\|s_k\|}\frac{\|s_k\|}{\|e_k\|}\right).
$$

因为 $\|s_k\|\le\|e_k\|+\|e_{k+1}\|\le(3/2)\|e_k\|$，右端趋零，证明

$$
\boxed{\frac{\|x_{k+1}-x_*\|}{\|x_k-x_*\|}\to0.}
$$

这是局部 Q-超线性收敛。注意不应从分式趋零进一步声称有固定二次阶；它描述的是相邻误差比趋于零。

## 131.5 方向条件的反向与有限终止例子

在一般精确拟 Newton 序列中，若 $x_k\to x_*$、$F'(x_*)=J$ 可逆，且非零误差满足 $\|e_{k+1}\|/\|e_k\|\to0$，那么 $\|s_k\|/\|e_k\|\to1$，由于 $E_ks_k=-Je_{k+1}+Je_k-F(x_k)$，可得

$$
\frac{\|E_k s_k\|}{\|s_k\|}
\le\frac{\|J\|\|e_{k+1}\|+\|Je_k-F(x_k)\|}{\|s_k\|}
\longrightarrow0.
$$

反方向若已知局部线性收敛，则第4节恒等式给方向条件足以推出超线性。因此这是贴合迭代轨迹的精确判据，而非所有方向的矩阵一致逼近要求。

例如 $F(x_1,x_2)=(x_1,x_2)$，初始 $x_0=(a,0)$、$B_0=\operatorname{diag}(b,c)$，其中 $a\ne0,b,c>0$。第一步只沿 $e_1$，割线使更新后第一对角元变为一，第二对角元保持 $c$；若第一步还未到达根，第二步沿同方向精确到达根。如果 $c\ne1$，矩阵始终未识别第二方向，却完全成功求根。这说明学习到正确的活动方向足以满足求根目标。

## 习题

<div data-mb-exercise="ch131-ex01">

从 Frobenius 正交分解推导最小改变量 Broyden 更新，并给出其逆矩阵公式及分母为零时的障碍。

</div>

<div data-mb-exercise="ch131-ex02">

建立误差矩阵平方账本及 Lipschitz Jacobian 下的割线偏差界、Taylor 剩余界。

</div>

<div data-mb-exercise="ch131-ex03">

证明第3节显式小邻域条件保证所有更新矩阵可逆且误差至少线性收敛。

</div>

<div data-mb-exercise="ch131-ex04">

从平方账本求和得到方向条件，严格推出 Q-超线性收敛并证明一般精确拟 Newton 序列的方向条件反向。

</div>

<div data-mb-exercise="ch131-ex05">

对 $F(x)=x$、$x_0=(3,0)$、$B_0=\operatorname{diag}(2,4)$ 求两步精确迭代及矩阵误差，解释为何不需要全矩阵收敛。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十一章)
