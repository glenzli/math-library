# 第四十九章　分拆轮廓的条件高斯波动：固定面积会减掉一条协方差方向

极限形状是一条确定曲线，但在有限样本里，每个横坐标的高度都会上下波动。独立的几何占位让未固定面积的协方差容易计算；固定总和以后，不能只说不同位置仍近似独立，因为同一个面积条件将各位置联系起来。本章把若干轮廓高度与总和一起作高斯近似，再用总和方向上的 Fourier 反演处理精确条件。结果是一份很明确的修正：原协方差减掉一项秩一矩阵，恰好扣除与总面积的共同变化。

## 49.1 联合协方差与中心极限

取固定 $x_1,\ldots,x_b>0$，沿用[轮廓记号](48_uniform_partition_ferrers_limit_shape.md) $N_i=N_t(x_i)$、$F_t(x_i)=tN_i$。定义

$$
 Z_i=\sqrt t\,(N_i-\mathbb E_tN_i),\qquad
 U=t^{3/2}(S-\mu(t)),\qquad
 H(y)=\frac{\mathrm e^{-y}}{(1-\mathrm e^{-y})^2}.
$$

$H(jt)$ 是几何重数 $X_j$ 的方差。由独立性和 Riemann 和，$Z=(Z_1,\ldots,Z_b)$ 的协方差及其与 $U$ 的协方差分别趋于

$$
 \Sigma_{ij}=\int_{\max(x_i,x_j)}^\infty H(y)\,dy
             =\frac1{\mathrm e^{\max(x_i,x_j)}-1},\qquad
 \gamma_i=\int_{x_i}^\infty yH(y)\,dy
          =\frac{x_i}{\mathrm e^{x_i}-1}+f(x_i).
$$

第二个积分的显式式子来自对 $(\mathrm e^y-1)^{-1}$ 分部积分；而 $U$ 的方差趋于 $2A$，因为 $A=\pi^2/6$ 且 $t^3v(t)\to2A$。

对固定实数 $z$ 与 $\xi\in\mathbb R^b$，联合特征函数中，重数 $X_j$ 的系数是

$$
 \vartheta_j=t^{3/2}z j+\sqrt t\sum_{i:jt\ge x_i}\xi_i.
$$

和[总和的 Fourier 展开](43_partition_local_limit_and_hardy_ramanujan_asymptotic.md)一样，中心化后指数中的二阶项正是联合协方差的二次型。余项由 $\sum_{j,k}k^2\mathrm e^{-tjk}|\vartheta_j|^3$ 控制；用 $(a+b)^3\le4(a^3+b^3)$（$a,b\ge0$），总和部分给 $O(t^{9/2}t^{-4})=O(\sqrt t)$；轮廓部分只在 $jt\ge x_*:=\min_i x_i>0$ 出现，那里 $\sum_{j,k} k^2\mathrm e^{-tjk}=O(t^{-1})$，因为对 $j$ 求和后由 $C t^{-1}\sum_k k^2\mathrm e^{-k x_*}$ 支配。所以余项也为 $O(\sqrt t)$。从而联合特征函数趋于

$$
 \exp\!\left[-\tfrac12
    (2Az^2+2z\,\xi^\mathsf T\gamma+\xi^\mathsf T\Sigma\xi)\right].
$$

## 49.2 留一段不受轮廓观测干扰的频率控制

下面固定 $t=\sqrt{A/n}$。对 $\mathbf1_{\{S=n\}}$ 反演，条件特征函数是两个 Fourier 积分之比。分子在积分核中多乘了 $\exp(i\xi^\mathsf T Z)$，因此不能仅凭上一章无权 $\phi_t(u)$ 的绝对值上界就控制它：这个额外相位改变了部分大小的因子。

但可取固定区间 $[a,b_0]\subset(0,x_*)$ 且 $a<b_0$。对整数段 $a\le jt\le b_0$，轮廓没有用到这些重数，因而它们的因子完全没有被 $\xi$ 改变；其余因子的绝对值都不超过一。原来的三段论证适用于这段连续大小：在小角区由 $\sum j^2$ 给出 $\exp(-c u^2/t^3)$ 的界；在 $u/t$ 位于离零紧区间时，用 $\int_a^{b_0}(1-\cos(vy))dy$ 的正下界；在更远处，用连续整数段的几何和界。故分子的中央积分仍可由高斯支配，中央外仍指数小。要留出的并不是某个指定的部件，而是一整段尚未被任何观测使用的大小。

## 49.3 条件协方差的秩一修正

**定理。** 在均匀 $n$ 分拆下，向量

$$
 \left(\,\frac{F_t(x_i)-f(x_i)}{\sqrt t}\,\right)_{i=1}^b
$$

依分布趋于中心高斯，其协方差矩阵为

$$
 \Sigma-\frac{\gamma\gamma^\mathsf T}{2A}.
$$

**证明。** 先用 $Z$ 的中心。条件特征函数的分子是

$$
 \frac1{2\pi}\int_{-\pi}^{\pi}
      \mathbb E_t[\exp(i\xi^\mathsf T Z+i uS)]\mathrm e^{-iun}\,du .
$$

除以 $t^{3/2}$ 后，令中央区 $u=zt^{3/2}$，用上节的支配和两端界。因 $(n-\mu(t))t^{3/2}\to0$，分子极限为 $1/(2\pi)$ 乘第 1 节的联合高斯特征函数对 $z$ 的积分。分母 $\Pr_t(S=n)$ 在除以 $t^{3/2}$ 后的极限，就是同一积分取 $\xi=0$。对 $z$ 完成平方并取比，得到

$$
 \exp\!\left[-\frac12\,\xi^\mathsf T
             \left(\Sigma-\frac{\gamma\gamma^\mathsf T}{2A}\right)\xi\right].
$$

这确是高斯特征函数：矩阵为联合协方差中去掉总和方向后的 Schur 补，因联合协方差半正定且 $2A>0$ 而半正定。最后 $\mathbb E_t N_i=f(x_i)/t+O(1)$，将 $Z_i$ 的中心改为确定曲线只改变 $O(\sqrt t)$，不影响极限。也就是说，固定面积并未让点态波动消失，只减去与全图面积线性相关的部分。

## 习题

<div data-mb-exercise="ch49-ex01">

从 $H(y)=\mathrm e^{-y}/(1-\mathrm e^{-y})^2$ 直接算出 $\int_x^\infty H(y)\,dy$ 与 $\int_x^\infty yH(y)\,dy$。

</div>

<div data-mb-exercise="ch49-ex02">

令 $x=\log2$。求单点轮廓的未条件高斯方差与条件方差，写出固定面积扣掉的那一项。

</div>

<div data-mb-exercise="ch49-ex03">

证明任意固定 $x>0$ 的条件单点方差严格为正。提示：在以 $H(y)dy$ 为权的内积中比较函数 $y$ 与 $\mathbf1_{\{y\ge x\}}$。

</div>

<div data-mb-exercise="ch49-ex04">

计算下列两高斯积分之比，并说明它对应条件协方差的哪一部分：

$$
 \frac{\int_{\mathbb R}\exp(-Az^2-z\,\xi^\mathsf T\gamma
                 -\xi^\mathsf T\Sigma\xi/2)\,dz}
      {\int_{\mathbb R}\exp(-Az^2)\,dz}.
$$

</div>

<div data-mb-exercise="ch49-ex05">

若 $x_1=3/2$、$x_2=4$，给出一段可用于分子远频率控制、又完全不受这两个轮廓观测改变的大小区间。若把 $x_1$ 改为零，这个论证的哪条前提会失效？

</div>
