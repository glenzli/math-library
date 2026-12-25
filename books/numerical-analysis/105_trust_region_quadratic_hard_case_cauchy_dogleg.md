# 第一百零五章 信赖域二次子问题、困难情形与 Cauchy、Dogleg 步

前几章的拟牛顿法先固定方向，再通过线搜索判断前进多远。当 Hessian 本身不正定，直接求牛顿方向可能产生上升方向；即使模型正定，远距离处的局部二次近似也可能不可靠。信赖域方法改为在有限球内最小化二次模型，把方向和长度同时纳入模型。本章先精确刻画这一球约束二次问题的全局解，再构造廉价而有足够下降保证的近似步。

## 105.1 全局最优性判据

给定 $g\in\mathbb R^d$、实对称矩阵 $B$、半径 $\Delta>0$，令
$$
m(p)=g^Tp+\tfrac12p^TBp,\qquad\|p\|\le\Delta.
$$
球紧致，故最小点存在，目标未必凸。一个可检验的全局最优性充要条件为：存在标量 $\lambda\ge0$，使
$$
(B+\lambda I)p=-g,\quad B+\lambda I\succeq0,\quad
\|p\|\le\Delta,\quad \lambda(\Delta-\|p\|)=0 .
$$
先证充分性。由驻点方程，对任意可行 $q$ 配方，
$$
m(q)-m(p)=\tfrac12(q-p)^T(B+\lambda I)(q-p)
+\tfrac\lambda2(\|p\|^2-\|q\|^2).
$$
第一项非负；若 $\lambda=0$，第二项零；若 $\lambda>0$，$\|p\|=\Delta$，第二项也非负。因此 $p$ 是全局最小点。如果 $B+\lambda I\succ0$，第一项在 $q\ne p$ 时严格正，解唯一。

必要性：若最小点在球内，通常无约束一、二阶必要条件给 $\lambda=0$、$Bp=-g$ 及 $B\succeq0$。若在球面上，$\|p\|^2-\Delta^2$ 的梯度 $2p\ne0$，一阶 KKT 条件给某 $\lambda\ge0$ 与 $(B+\lambda I)p=-g$（用 $\lambda/2$ 作约束乘子）。还必须证明完整半正定性而非仅切空间二阶条件。对任意单位向量 $v$ 且 $p^Tv\ne0$，取球面上的反射点 $q=p-2(p^Tv)v$，有 $\|q\|=\|p\|$，配方给
$$
0\le m(q)-m(p)=2(p^Tv)^2v^T(B+\lambda I)v.
$$
故所有不垂直于 $p$ 的单位方向二次型非负；由连续性也覆盖垂直方向。因此 $B+\lambda I\succeq0$，必要性完成。

## 105.2 谱分解与困难情形

令 $B=U\operatorname{diag}(\theta_1,\dots,\theta_d)U^T$，$\theta_1\le\cdots\le\theta_d$，$h=U^Tg$。由上一节，乘子必满足 $\lambda\ge\lambda_0=\max(0,-\theta_1)$。

对 $\lambda>\lambda_0$，定义
$$
p(\lambda)=-U\left(\frac{h_i}{\theta_i+\lambda}\right)_{i=1}^d,\qquad
\psi(\lambda)=\|p(\lambda)\|^2=\sum_i\frac{h_i^2}{(\theta_i+\lambda)^2}.
$$
当 $g\ne0$，$\psi'(\lambda)=-2\sum_i h_i^2/(\theta_i+\lambda)^3<0$，故严格递减到零。若 $\lim_{\lambda\downarrow\lambda_0}\psi(\lambda)>\Delta^2$，则在 $(\lambda_0,\infty)$ 中有唯一解 $\psi=\Delta^2$，其对应向量即唯一全局最优步。该一维方程可用括区间二分或保障牛顿求解；例如上端 $\lambda>\max(\lambda_0,\|g\|/\Delta-\theta_1)$ 保证 $\|p(\lambda)\|<\Delta$。

余下情形要求检查下端矩阵 $A=B+\lambda_0I$。若 $g$ 在 $\ker A$ 上有非零投影，$\psi$ 下端极限为无穷，已归于上一情形。若正交于 $\ker A$，则可定义最小范数方程解
$$
p_0=-A^\dagger g=-U\left(\mathbf1_{\theta_i+\lambda_0>0}\frac{h_i}{\theta_i+\lambda_0}\right)_{i=1}^d,
$$
这里零特征值对应分量直接取零，不执行除零运算。若 $\|p_0\|\le\Delta$ 且 $\lambda_0=0$，则 $p_0$ 可行并满足全部判据。若 $\lambda_0>0$，则必须补足到球面，取
$$
p=p_0+z,\quad z\in\ker A,\qquad
\|z\|^2=\Delta^2-\|p_0\|^2.
$$
由于 $p_0\perp\ker A$，这样得到的每个 $p$ 都满足全局最优性判据。该负特征方向上的补足操作称为困难情形（hard case）；仅从 $g$ 生成搜索空间可能漏掉所需方向。若 $g=0$，同一分类仍适用：$B\succeq0$ 时零步最优，$\theta_1<0$ 时任一最小特征值方向的长度 $\Delta$ 向量最优。

例如 $B=\operatorname{diag}(-2,1)$、$g=(0,1)^T$、$\Delta=1$，有 $\lambda_0=2$、$p_0=(0,-1/3)^T$，补足得两解
$$
p=(\pm2\sqrt2/3,-1/3)^T,\qquad m(p)=-7/6.
$$
仅沿负梯度方向搜索会取 $p=(0,-1)^T$、目标 $-1/2$，严格较差。

## 105.3 Cauchy 步与统一下降量

精确解未必适合高维问题。最廉价的方法是在负梯度射线上取最小步。若 $g\ne0$，写 $p_C=-t_Cg$，令
$$
t_C=
\begin{cases}
\min(\Delta/\|g\|,\ \|g\|^2/(g^TBg)), &g^TBg>0,\\
\Delta/\|g\|,&g^TBg\le0 .
\end{cases}
$$
这由一变量二次函数 $m(-tg)=-t\|g\|^2+t^2g^TBg/2$ 在闭区间 $0\le t\le\Delta/\|g\|$ 上的最小化直接得到。若 $g=0$ 则取 $p_C=0$。

令 $M=\|B\|$ 为谱算子范数，对 $M=0$ 约定 $\|g\|/M=+\infty$（这里只考虑 $g\ne0$）。在单位负梯度方向 $d=-g/\|g\|$ 上取长度 $\ell=\min(\Delta,\|g\|/M)$，则
$$
-m(\ell d)=\ell\|g\|-\tfrac12\ell^2d^TBd
\ge\tfrac12\ell\|g\|.
$$
因 Cauchy 步是射线最优步，故
$$
\boxed{m(0)-m(p_C)\ge\tfrac12\|g\|\min(\Delta,\|g\|/M).}
$$
即使 $B$ 不正定，也有此下降保证。该界只关心至少减少多少模型目标，不要求近似步逼近精确最优向量。下一章的全局收敛将只依赖这一类下降证书。

## 105.4 正定模型下的 Dogleg 折线

假设 $B\succ0$、$g\ne0$。无约束牛顿步 $p_N=-B^{-1}g$，无约束负梯度极小步 $p_U=-\alpha g$，其中 $\alpha=\|g\|^2/(g^TBg)$。Dogleg 路径先从零到 $p_U$，再沿直线到 $p_N$。由 Cauchy–Schwarz，
$$
(g^TBg)(g^TB^{-1}g)\ge\|g\|^4,
$$
所以 $p_U^T(p_N-p_U)\ge0$。这使第二段上的 $\|p_U+t(p_N-p_U)\|$ 随 $t\in[0,1]$ 非递减；若第二段非退化，则严格递增。模型沿第一段递减到 $p_U$，沿第二段的导数为
$$
\frac d{dt}m(p_U+t(p_N-p_U))
=-(1-t)(p_N-p_U)^TB(p_N-p_U)\le0,
$$
因为 $Bp_N=-g$。给定半径，若 $p_N$ 可行就取它；若 $\Delta\le\|p_U\|$ 就在第一段取边界点；否则在第二段解唯一的边界交点方程。此步总可行，且不劣于 Cauchy 步。若 $p_U=p_N$，第二段无需处理。Dogleg 并不一般等于球约束精确解，也不能在 $B$ 不正定时不经修改套用这条折线的性质。

## 习题

<div data-mb-exercise="ch105-ex01">

证明信赖域二次子问题的全局最优性充要条件；特别解释边界反射为何给完整半正定性。

</div>
<div data-mb-exercise="ch105-ex02">

通过谱分解说明何时乘子由一维严格递减方程决定，何时需要在零空间补足长度。

</div>
<div data-mb-exercise="ch105-ex03">

精确求解本章的二维困难情形例子；再将半径改为 $1/4$，求唯一最优步。

</div>
<div data-mb-exercise="ch105-ex04">

推导 Cauchy 步公式和下降量下界，处理 $B=0$ 或 $g^TBg\le0$ 的情形。

</div>
<div data-mb-exercise="ch105-ex05">

证明正定模型的 Dogleg 路径范数非递减、模型非递增，因而边界截断步至少达到 Cauchy 下降。

</div>

[本章习题解答](SOLUTIONS.md#第一百零五章)
