# 第八章　求一圈回到原点：打靶、相位与周期导数

对一个周期振荡，沿轨道起步的每个点都能在同一个周期后回到自己。数值求解若只问「从哪儿出发、多久回到原点」，就存在整圈同样正确的答案，Newton 方程会缺少一个定位条件。但这个自由方向并不是要删除的动力学模式：它恰好是沿原轨道前后挪动的时间方向。本章给解指定经过截面的时刻，然后比较两种量法：固定运行一整圈，和让扰动后的轨道自己找到下一次过截面的时刻。二者少算或多算的那一小段时间，也正是周期对参数变化的灵敏度所需的信息。

## 8.1 打靶方程的一个自由方向

设 $\dot x=f(x,\lambda)$ 是定义在欧氏开集上的 $C^2$ 自治方程，参数 $\lambda$ 此处为实数。记局部流为 $\Phi_\lambda^t(x)$。给定参数 $\lambda_*$ 的非恒定周期轨道，选其上一点 $x_*$ 和正周期 $T_*$，设流在该轨道附近、所需时刻和参数上有定义。记
$$
a=f(x_*,\lambda_*),\qquad M=D_x\Phi_{\lambda_*}^{T_*}(x_*).
$$
由流的初值唯一性，非恒定轨道上 $a\ne0$。对流的交换关系 $\Phi^t(\Phi^s(x))=\Phi^s(\Phi^t(x))$ 在 $s=0$ 求导，得到 $D_x\Phi^t(x) f(x)=f(\Phi^t(x))$。在周期点取 $t=T_*$，即 $Ma=a$。这个总是出现的特征值 $1$ 不说明有另一个分支；它先记录了起步时刻的自由。

**定理 8.1（相位边接与可逆条件）。** 选固定向量 $c$，在未知初值 $x$、周期 $T$ 上求
$$
\Phi_\lambda^T(x)-x=0,\qquad c^{\mathsf T}(x-x_*)=0.
\tag{8.1}
$$
在原解处关于 $(x,T)$ 的 Jacobian 是
$$
\mathcal J=\begin{pmatrix}M-I&a\\c^{\mathsf T}&0\end{pmatrix}.
\tag{8.2}
$$
它可逆，当且仅当 $c^{\mathsf T}a\ne0$ 且 $1$ 是 $M$ 的代数单重特征值。在这些条件下，式 (8.1) 在原参数附近给出唯一的局部 $C^1$ 解支（只在所选相位与附近周期范围内）。

**证明。** 对第一条式子分别求初值和时间的导数，得到矩阵前一行块；最后一行来自相位条件。若 $c^{\mathsf T}a=0$，则 $(a,0)$ 在核中。若 $\ker(M-I)$ 至少二维，必有其中的非零向量同时被 $c^{\mathsf T}$ 消去，故矩阵也奇异。若几何重数为 $1$、代数重数大于 $1$，则存在广义特征向量 $h$ 使 $(M-I)h=a$（可直接从长度至少二的 Jordan 链取得）。在 $c^{\mathsf T}a\ne0$ 时，从 $h$ 减去适当倍数的 $a$，让它落入相位超平面；再给时间分量 $-1$，即构成核向量。

反过来，若 $1$ 代数单重，$\ker(M-I)=\mathrm{span}\{a\}$，且 $a$ 不在 $\mathrm{ran}(M-I)$。取唯一的左特征协向量 $w$，满足
$$
w^{\mathsf T}(M-I)=0,\qquad w^{\mathsf T}a=1.
\tag{8.3}
$$
它存在是因为 $\mathrm{ran}(M-I)$ 余维为一且不含 $a$。若 $(h,\tau)$ 在矩阵 (8.2) 的核内，左乘 $w^{\mathsf T}$ 得 $\tau=0$，继而 $h$ 是 $a$ 的倍数；相位横截给 $h=0$。因此方阵可逆，最后的局部结论由隐函数定理得到。

## 8.2 固定运行时间与回到截面不是同一个微分

第四章用一条横截面定义了回归映射。在这里，截面是 $c^{\mathsf T}(x-x_*)=0$，起点扰动 $h$ 满足 $c^{\mathsf T}h=0$。对附近的 $x$，可由隐函数定理解出附近的回归时间 $\tau(x)$，因为
$$
\partial_T\left[c^{\mathsf T}(\Phi_{\lambda_*}^T(x_*)-x_*)\right]_{T=T_*}
=c^{\mathsf T}a\ne0.
$$
这描述接近 $T_*$ 的那次过截面，不声称没有更早的交点。由隐式微分，
$$
D\tau(x_*)h=-\frac{c^{\mathsf T}Mh}{c^{\mathsf T}a},\qquad
D(\Phi^{\tau(\cdot)}(\cdot))(x_*)h=\left(I-\frac{a c^{\mathsf T}}{c^{\mathsf T}a}\right)Mh .
\tag{8.4}
$$
所以先套 $M$，再沿流方向把结果投回截面。相对于分解 $\mathbb R^d=\mathrm{span}\{a\}\oplus\ker(c^{\mathsf T})$，$M$ 的矩阵是块上三角，其中第一对角块是 $1$，第二对角块是式 (8.4) 的截面导数。原周期点的其余特征乘子就等于截面导数的特征值（计代数重数）。相位条件不会把一个真正的横向乘子 $1$ 也消掉。

## 8.3 只算周期变化，为什么可以消去初值变化

令 $\gamma(t)=\Phi_{\lambda_*}^t(x_*)$、$A(t)=D_x f(\gamma(t),\lambda_*)$。设 $U(t)$ 为变分方程 $\dot U=A(t)U$、$U(0)=I$ 的矩阵解，则 $U(T_*)=M$。同一初值下对参数微分，所得 $z(t)=\partial_\lambda\Phi_{\lambda_*}^t(x_*)$ 满足
$$
\dot z=A(t)z+f_\lambda(\gamma(t),\lambda_*),\qquad z(0)=0.
$$
这些等式来自对流方程求导；在原轨道的有限时间内，$C^2$ 假设保证该导数存在。

**命题 8.2（周期灵敏度的伴随公式）。** 在定理 8.1 的可逆条件下，令 $p(t)=U(t)^{-\mathsf T}w$，其中 $w$ 由式 (8.3) 给出，则 $p(T_*)=p(0)$、$p(t)^{\mathsf T}f(\gamma(t),\lambda_*)=1$，并有
$$
T'(\lambda_*)=-\int_0^{T_*}p(t)^{\mathsf T} f_\lambda(\gamma(t),\lambda_*)\,dt .
\tag{8.5}
$$

**证明。** 变分方程的基本矩阵可逆（线性常微分方程向后也有唯一解），所以 $\dot p=-A(t)^{\mathsf T}p$。由于 $M^{\mathsf T}w=w$，$p(T_*)=M^{-\mathsf T}w=w$。又 $U(t)a=f(\gamma(t),\lambda_*)$，故顺流的归一化由式 (8.3) 保持。对式 (8.1) 的第一条沿解支求导，得 $(M-I)x'(\lambda_*)+a T'(\lambda_*)=-z(T_*)$。左乘 $w^{\mathsf T}$ 消去初点导数，得到 $T'=-w^{\mathsf T}z(T_*)$。最后 $\frac d{dt}(p^{\mathsf T}z)=p^{\mathsf T} f_\lambda$，从 $0$ 积到 $T_*$，并用 $z(0)=0$，得到式 (8.5)。换截面会改动初点导数，但这里消去的正是这一项。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在圆环坐标 $(r,\vartheta)$ 中取 $\dot r=-\kappa(r-1)$、$\dot\vartheta=\omega$，$\kappa,\omega>0$。从 $(1,0)$ 出发，求周期、$M$ 与 $a$。比较选 $\vartheta=0$ 和选 $r=1$ 作为相位条件时边接矩阵能否可逆。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 取 $\dot r=0$、$\dot\vartheta=1+(r-1)$，在 $r=1$ 处用局部坐标顺序 $(\vartheta,r)$。求一圈后的变分矩阵，构造一个相位横截却仍使式 (8.2) 奇异的实例。为什么这个例子中的几何单重不够？

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 在某条周期轨道的线性化上，取 $M=\operatorname{diag}(1,1/2,1/4)$、$a=(2,0,0)^{\mathsf T}$、$c=(3,1,1)^{\mathsf T}$。求解 $\mathcal J(h,\tau)^{\mathsf T}=(4,1,-3/4,0)^{\mathsf T}$；并写出在截面上用后两坐标表示的回归导数。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 将练习 8.1 的角频率换成 $\omega_0+\lambda$，在 $\omega_0+\lambda>0$ 的参数区间工作。计算式 (8.5) 的伴随积分，并与显式周期的导数比较。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 给定一个满足定理 8.1 的自治方程 $\dot x=f_0(x)$，把场乘上整体速度因子 $1+\lambda$，只考虑 $\lambda$ 近于零。证明原轨道的集合不变、其周期变为 $T_*/(1+\lambda)$。在 $\lambda=0$ 处，不用显式周期，再以式 (8.5) 求出相同的一阶导数。

</div>
