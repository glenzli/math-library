# 第一百三十章　共轭梯度法与能量误差最小化

实对称正定的系数矩阵诱导一个能量内积，因而可以在 Krylov 仿射空间内最小化误差的能量范数。该最优性条件不同于 GMRES 的欧氏残差最小化，并可利用正定自伴结构建立仅依赖最近搜索方向的短递推。本章推导共轭梯度法的精确递推，证明搜索方向的共轭性、残差正交条件及有限步终止，并利用多项式估计给出经典的条件数收敛界。

## 130.1 能量内积及 Galerkin 最优条件

设 $A\in\mathbb R^{n\times n}$ 实对称正定，$b\in\mathbb R^n$。记精确解为 $x_*=A^{-1}b$，初始残差 $r_0=b-Ax_0$。对任意 $v,w$ 定义
$$
\langle v,w\rangle_A=v^{\mathsf T}Aw,\qquad
\|v\|_A=\sqrt{v^{\mathsf T}Av}.
$$
上式分别定义能量内积与能量范数。二次函数 $\varphi(x)=\frac12 x^{\mathsf T}Ax-b^{\mathsf T}x$ 满足
$$
\varphi(x)-\varphi(x_*)=\tfrac12\|x-x_*\|_A^2.
$$

设 $\mathcal K_k=\mathcal K_k(A,r_0)$，$\mathcal K_0=\{0\}$；若 $r_0=0$，即已得到精确解，约定各 Krylov 子空间均为零空间。在仿射候选空间 $x_0+\mathcal K_k$ 中，正定内积下的正交投影保证存在唯一候选向量 $x_k$ 使 $\|x_k-x_*\|_A$ 最小。最优条件为
$$
v^{\mathsf T}A(x_*-x_k)=v^{\mathsf T}r_k=0
\quad\text{对所有 }v\in\mathcal K_k,
\tag{130.1}
$$
即残差垂直于 $\mathcal K_k$（关于欧氏内积）。反之，若某候选向量满足该条件，则由正交分解知其为唯一能量最优解。

## 130.2 共轭梯度递推、正交性与终止

若 $r_0=0$ 则已得到精确解。否则取 $p_0=r_0$。若 $r_k\ne0$，使用递推
$$
\begin{aligned}
\alpha_k&=\frac{r_k^{\mathsf T}r_k}{p_k^{\mathsf T}Ap_k},\\
x_{k+1}&=x_k+\alpha_kp_k,\qquad
r_{k+1}=r_k-\alpha_kAp_k.
\end{aligned}
\tag{130.2}
$$
当 $r_{k+1}=0$ 时停止；否则定义
$$
\beta_k=\frac{r_{k+1}^{\mathsf T}r_{k+1}}{r_k^{\mathsf T}r_k},\qquad
p_{k+1}=r_{k+1}+\beta_kp_k.
\tag{130.3}
$$

**定理 130.1（共轭梯度的能量最优性与有限步终止）。** 在精确算术下，上述递推在终止前各步均有定义，$p_0,\ldots,p_k$ 是 $\mathcal K_{k+1}$ 的一组关于 $A$ 内积两两正交的基，并且 $r_k\perp\mathcal K_k$。因而 $x_k$ 是 $x_0+\mathcal K_k$ 中唯一能量最优近似；至多 $n$ 步获得精确解。

**证明。** 从 $k=0$ 开始，$p_0=r_0\ne0$，张成 $\mathcal K_1$，$r_0$ 垂直于零空间 $\mathcal K_0$。假设这些性质已成立到第 $k$ 步，且 $r_k\ne0$。由 $p_k\ne0$ 及正定性，$\alpha_k$ 的分母正。因为 $r_k=p_k-\beta_{k-1}p_{k-1}$ 当 $k\ge1$（$k=0$ 时两者相等），以及 $r_k\perp\mathcal K_k$，
$$
r_k^{\mathsf T}p_k=\|r_k\|^2.
$$
因此对 $j=k$，
$$
r_{k+1}^{\mathsf T}p_k
=r_k^{\mathsf T}p_k-\alpha_kp_k^{\mathsf T}Ap_k=0.
$$
对 $j<k$，旧残差与 $p_j$ 正交且 $p_j^{\mathsf T}Ap_k=0$，故 $r_{k+1}^{\mathsf T}p_j=0$。由这些向量张成该子空间可知 $r_{k+1}\perp\mathcal K_{k+1}$。又由递推知 $x_{k+1}\in x_0+\mathcal K_{k+1}$，因此满足最优条件 (130.1)。

若 $r_{k+1}=0$，即得精确解。否则证明该残差属于 $\mathcal K_{k+2}$：由 $x_{k+1}-x_0\in\mathcal K_{k+1}$，可写 $r_{k+1}=r_0-A(x_{k+1}-x_0)\in\mathcal K_{k+2}$。该残差非零且正交于 $\mathcal K_{k+1}$，故不属于该子空间。由 (130.3)，$p_{k+1}$ 亦属于 $\mathcal K_{k+2}$，且不属于 $\mathcal K_{k+1}$。

以下证明新方向与所有既有方向 $A$ 正交。若 $0\le j<k$，由 (130.2) 得 $Ap_j=(r_j-r_{j+1})/\alpha_j$。其中 $r_j,r_{j+1}$ 都属于 $\mathcal K_{k+1}$，所以 $r_{k+1}^{\mathsf T}Ap_j=0$，且既有方向 $p_k$ 与 $p_j$ 已 $A$ 正交，因此 $p_{k+1}^{\mathsf T}Ap_j=0$。若 $j=k$，利用 $r_k\in\mathcal K_{k+1}$，
$$
r_{k+1}^{\mathsf T}Ap_k
=-\|r_{k+1}\|^2/\alpha_k.
$$
而 $\beta_k p_k^{\mathsf T}Ap_k=\|r_{k+1}\|^2/\alpha_k$，两项之和为零，故 $p_{k+1}^{\mathsf T}Ap_k=0$。从而获得 $\mathcal K_{k+2}$ 中的 $k+2$ 个独立方向，而该空间维数不超过 $k+2$，故这组方向构成该空间的一组基，归纳完成。

每个非零新残差均使 Krylov 子空间的维数增加一，而全空间的维数为 $n$，因此到第 $n$ 步后残差必为零；否则将存在 $n+1$ 个独立方向。这证明有限步终止性。$\square$

搜索方向关于 $A$ 内积互相正交，称为共轭方向：对于不同的搜索方向 $p_i,p_j$，有 $p_i^{\mathsf T}Ap_j=0$。残差则在普通内积下互相正交，因为每个旧残差属于对应的 Krylov 子空间，而后续残差垂直于该空间。

## 130.3 能量误差的 Chebyshev 多项式界

定义初始误差 $e_0=x_*-x_0$，则 $r_0=Ae_0$。第 $k$ 步的候选误差可写成
$$
e=x_*-x_0-q(A)r_0=(I-Aq(A))e_0=p(A)e_0,
$$
其中 $\deg p\le k,p(0)=1$；反之亦成立。因此定理 130.1 给出
$$
\|x_*-x_k\|_A=\min_{\deg p\le k,\ p(0)=1}\|p(A)e_0\|_A.
\tag{130.4}
$$
若 $r_0\ne0$，由 $r_0=Ae_0$ 及 $A$ 可逆知 $p(A)e_0=0$ 当且仅当 $p(A)r_0=0$。设 $s$ 为相对于 $r_0$ 的最小多项式次数，由第129章的归一化论证知存在次数 $s$ 的消失多项式满足 $p(0)=1$，且所有次数小于 $s$、满足 $p(0)=1$ 的多项式不能使误差为零。结合 (130.4)，共轭梯度在精确算术下首次得到精确解的步数恰为 $s$。设谱包含于 $[a,c]$ 且 $0<a<c$，记 $\kappa=c/a$。通过正交谱分解有
$$
\|p(A)e_0\|_A^2
=\sum_i\lambda_i|p(\lambda_i)|^2|u_i^{\mathsf T}e_0|^2
\le\max_{\lambda\in[a,c]}|p(\lambda)|^2\|e_0\|_A^2.
$$
取候选多项式 $p(z)=(1-2z/(a+c))^k$ 即得误差收敛因子 $((c-a)/(c+a))^k$。采用 Chebyshev 多项式可得到更小的渐近收敛因子。

令 $T_k$ 为第 $k$ 次 Chebyshev 多项式，由 $T_k(\cos\theta)=\cos(k\theta)$ 定义（通过递推 $T_{k+1}(t)=2tT_k(t)-T_{k-1}(t)$ 知确为多项式）。因此 $|T_k(t)|\le1$ 对 $t\in[-1,1]$。对 $t>1$，递推恒等式还给出
$$
T_k(t)=\tfrac12\bigl((t+\sqrt{t^2-1})^k+(t-\sqrt{t^2-1})^k\bigr).
$$
右侧满足同一递推和初值 $T_0=1,T_1=t$，故恒等式成立。

**命题 130.2（共轭梯度能量误差界）。** 当 $0<a<c$ 且 $k\ge1$，共轭梯度法满足能量误差上界
$$
\|x_*-x_k\|_A\le
2\left(\frac{\sqrt\kappa-1}{\sqrt\kappa+1}\right)^k
\|x_*-x_0\|_A.
\tag{130.5}
$$
若迭代此前已终止，约定其后 $x_k$ 为精确解。若 $a=c$，则一步即可解出。

**证明。** 选择满足 $p(0)=1$ 的次数至多 $k$ 的多项式
$$
p(z)=\frac{T_k((a+c-2z)/(c-a))}
{T_k((a+c)/(c-a))}.
$$
当 $z\in[a,c]$ 时，分子变量属于 $[-1,1]$，故绝对值至多一。记 $t_0=(a+c)/(c-a)>1$，有
$$
t_0+\sqrt{t_0^2-1}=
\frac{\sqrt c+\sqrt a}{\sqrt c-\sqrt a}.
$$
因此 $T_k(t_0)\ge\frac12((\sqrt c+\sqrt a)/(\sqrt c-\sqrt a))^k$，且分母正。由谱范数估计和 (130.4) 即得 (130.5)。若 $a=c$，正定谱分解给出 $A=aI$；若初始残差非零，一步 $\alpha_0=1/a$ 即得到真实解，否则无需迭代。$\square$

该界估计的是精确算术中的能量误差，不同于普通欧氏残差范数。虽然残差互相正交，残差的欧氏范数却未必逐步下降；而能量误差由仿射候选空间的嵌套性知非增。实际浮点计算还需检查残差及正交性误差，有限步终止定理并不意味着浮点迭代在 $n$ 步后必为精确解。

## 习题

<div data-mb-exercise="ch130-ex01">

**130.1** 取 $A=\operatorname{diag}(2,1)$、$b=(1,1)^{\mathsf T}$、$x_0=0$，计算共轭梯度的第一步，给出 $\alpha_0,x_1,r_1$，，故恒等式成立残差与初始 Krylov 空间正交。

</div>

<div data-mb-exercise="ch130-ex02">

**130.2** 沿用习题 130.1，求 $\beta_0,p_1,\alpha_1,x_2$，，故恒等式成立两个搜索方向 $A$ 正交且第二步给出精确解。

</div>

<div data-mb-exercise="ch130-ex03">

**130.3** 对 $A=\operatorname{diag}(4,9)$，比较同一步长规则所导出的简单区间多项式衰减比 $(c-a)/(c+a)$ 与 (130.5) 的 Chebyshev 衰减比，并给出三步时两个理论误差上界的系数。

</div>

<div data-mb-exercise="ch130-ex04">

**130.4** 假设 $A$ 实对称正定且 $r_0$ 已是 $A$ 的非零特征向量。由递推直接证明只需一步得到精确解，并说明搜索步长与该特征值的关系。

</div>

<div data-mb-exercise="ch130-ex05">

**130.5** 仍取 $A=\operatorname{diag}(2,1)$、$b=(1,1)^{\mathsf T}$、$x_0=0$，比较一步 GMRES 与一步共轭梯度的解、欧氏残差范数平方、能量误差平方，解释两个不同的最优性条件。

</div>
