# 第五十六章　把边界向外推一点，里面的总温度怎样变化

让一块板均匀发热，把边缘恒定保持在零温度，平衡后的总温度取决于板的形状。如果只把边缘一小段向外移，要预测总量的一阶变化，似乎得重解整块板的温度。但对 Dirichlet 问题，原解的边界法向导数已经够用；有漂移权重时也如此，关键是分清权重固定在空间中，还是被材料一起带走。

## 56.1 把变化的区域拉回一个固定区域

设 $(X^n,g)$ 是无边界的光滑黎曼流形，$n\ge2$，$f\in C^\infty(X)$。令 $D\subset X$ 是连通相对紧开集，其闭包为带非空光滑边界 $\Sigma$ 的紧流形。使用第五十三章的加权测度 $d\mu=e^{-f}dV_g$、边界测度 $d\sigma_f=e^{-f}dS_g$、算子 $L_f$ 与外法向 $\nu$。本章保持环境的 $g,f$ 固定。

取光滑紧支撑向量场 $V$，令 $\Phi_t$ 为其流，$D_t=\Phi_t(D)$。记 $\rho=\langle V,\nu\rangle$、$V_T=V-\rho\nu$（两者只在 $\Sigma$ 上使用）。定义内部和边界加权散度为
$$
 \operatorname{div}_f V=\operatorname{div}V-\langle\nabla f,V\rangle,\qquad
 \operatorname{div}_{\Sigma,f}W=\operatorname{div}_\Sigma W
                                 -\langle\nabla_\Sigma f,W\rangle
$$
（$W$ 为切向场）。给定固定的 $u,v\in H^1(D)$，将它们沿流送到 $D_t$，定义下列固定函数空间上的型：
$$
 \begin{aligned}
 a_t(u,v)&=\int_{D_t}\langle\nabla(u\circ\Phi_t^{-1}),
                         \nabla(v\circ\Phi_t^{-1})\rangle\,d\mu,\\
 b_t(u,v)&=\int_{\partial D_t}
            (\operatorname{Tr}u\circ\Phi_t^{-1})(\operatorname{Tr}v\circ\Phi_t^{-1})\,d\sigma_f,
 & \ell_t(u)&=\int_{D_t}u\circ\Phi_t^{-1}\,d\mu .
 \end{aligned}
$$
用撇号表示在 $t=0$ 的导数。把积分拉回 $D$ 后，体测度拉回因子的导数为 $\operatorname{div}_f V$：普通体积因子来自度量变分 $\mathcal L_V g$ 的半迹，权重因子来自 $-V(f)$。对边界，把度量变分只在切空间取迹，$\sum_i\langle\nabla_{e_i}V,e_i\rangle=\operatorname{div}_\Sigma V_T+\rho H_{\partial D}$，再减 $V(f)$ 后得到 $\operatorname{div}_{\Sigma,f}V_T+H_f\rho$，其中 $H_f=H_{\partial D}-\partial_\nu f$。所以
$$
 \begin{aligned}
 a'_0(u,v)
 &=\int_D\big[
  (\operatorname{div}_f V)\langle\nabla u,\nabla v\rangle
  -\langle\nabla_{\nabla u}V,\nabla v\rangle
  -\langle\nabla_{\nabla v}V,\nabla u\rangle\big]\,d\mu,\\
 b'_0(u,v)&=\int_\Sigma (\operatorname{Tr}u)(\operatorname{Tr}v)
               \big(\operatorname{div}_{\Sigma,f}V_T+H_f\rho\big)\,d\sigma_f,\\
 \ell'_0(u)&=\int_D u\operatorname{div}_f V\,d\mu.
 \end{aligned}
 \tag{56.1}
$$
第一式的后两项来自**逆**度量：若 $g_t=\Phi_t^*g$，则 $(g_t^{-1})'=-g^{-1}(\mathcal L_Vg)g^{-1}$。由于系数及其 $t$ 导数在紧闭包上一致光滑，三式最初对光滑函数的计算也给出型在相应算子范数中的导数；边界项使用迹连续性。特别地，固定 $u=1$，得 $\mu(D_t)'|_0=\int_\Sigma \rho\,d\sigma_f$。

## 56.2 解的变化为何在能量导数中抵消

令 $U_t$ 为 $D_t$ 上零 Dirichlet 边界条件的加权扭转函数：
$$
 -L_f U_t=1,\qquad U_t|_{\partial D_t}=0 .
$$
称 $\mathcal T_f(D_t)=\int_{D_t}U_t\,d\mu$ 为加权扭转刚度。令 $u_t=U_t\circ\Phi_t$，则弱方程是 $a_t(u_t,v)=\ell_t(v)$（$v\in H^1_0(D)$）。由 (54.1) 的零迹情形，以及小 $t$ 下拉回能量与 $a_0$ 一致等价，Riesz 定理给出唯一 $u_t$。光滑齐次 Dirichlet 椭圆正则性给 $U_t$ 光滑至边界，故后面可以对 $U_0$ 使用普通散度公式。

把 $a_t$ 看成从 $H^1_0(D)$ 到其对偶的算子 $A_t$；逆在小 $t$ 下有统一范数界，且由 $A_t^{-1}-A_0^{-1}=A_t^{-1}(A_0-A_t)A_0^{-1}$ 知它们在算子范数中连续。恒等式
$$
 u_t-u_0=A_t^{-1}\big[\ell_t-\ell_0-(A_t-A_0)u_0\big]
$$
与 (56.1) 给出 $u_t$ 在 $H^1_0(D)$ 中的可微性。写 $u=u_0=U_0$。因为用 $u_t$ 测试弱方程有 $\ell_t(u_t)=a_t(u_t,u_t)$，可将刚度写为 $2\ell_t(u_t)-a_t(u_t,u_t)$。求导时，两项含 $u'_0$ 的部分正好是 $2[\ell_0(u'_0)-a_0(u,u'_0)]=0$，所以
$$
 \mathcal T_f(D_t)'|_0=2\ell'_0(u)-a'_0(u,u).
 \tag{56.2}
$$
等价地，刚度是 $2\ell_t(v)-a_t(v,v)$ 在 $H^1_0(D)$ 上的最大值，因为从该表达式减去最大值刚好得到 $-a_t(v-u_t,v-u_t)$。在极大者处，先对函数本身作微小变化不会留下线性项；这就是 (56.2) 的抵消。

## 56.3 化成边界的 Hadamard 公式

令
$$
 J=(2u-|\nabla u|^2)V+2V(u)\nabla u .
$$
由乘积法则、Hessian 的对称性及 $L_fu=-1$，
$$
 \operatorname{div}_f J=(2u-|\nabla u|^2)\operatorname{div}_f V
                          +2\langle\nabla_{\nabla u}V,\nabla u\rangle .
$$
具体地，求导 $-|\nabla u|^2$ 的 $-2\nabla^2u(V,\nabla u)$ 与求导 $2V(u)$ 得到的 Hessian 项抵消；余下的 $2V(u)(1+L_fu)$ 为零。右侧正是 (56.2) 的被积式。边界上 $u=0$，因此 $\nabla u=(\partial_\nu u)\nu$；代入得 $\langle J,\nu\rangle=\rho(\partial_\nu u)^2$。加权散度定理遂给
$$
 \boxed{\mathcal T_f(D_t)'|_0
               =\int_\Sigma \rho\,(\partial_\nu u)^2\,d\sigma_f.}
 \tag{56.3}
$$
只有法向速度留了下来，$V$ 在内部如何延伸不出现在答案里。任意光滑 $\rho$ 都可在边界法向坐标中延拓成紧支撑 $V$。在一阶加权保体积的变形中，$\int_\Sigma\rho\,d\sigma_f=0$；因此刚度对所有此类变形的导数为零，当且仅当 $(\partial_\nu u)^2$ 在整个边界恒定。必要性可取 $\rho$ 为这个平方减去它的边界均值。这个准则是驻值条件，不判定驻值是最大还是最小。

在无权 Euclidean 球 $B_R$ 上，$u=(R^2-|x|^2)/(2n)$ 直接解方程，$\partial_\nu u=-R/n$。写 $\omega_n$ 为单位球体积，由径向积分得 $\mathcal T_0(B_R)=\omega_n R^{n+2}/[n(n+2)]$。若以速度 $1$ 增大半径，(56.3) 给 $(R/n)^2(n\omega_nR^{n-1})=\omega_n R^{n+1}/n$，恰等于直接求导。球满足刚才的一阶驻值条件；这里没有从驻值条件反推球形。若变化的量不是由固定右端项决定的刚度，而是边界谱值，类似的抵消仍然发生，只是还会加上边界归一化的变化。

## 习题

<div data-mb-exercise="ch56-ex01">

**练习 56.1。** 对任意光滑环境函数 $\psi$，证明 $\frac{d}{dt}|_{t=0}\int_{D_t}\psi\,d\mu=\int_\Sigma \rho\psi\,d\sigma_f$。解释它为什么既不只是 $\ell'_0(\psi)$，也不是对 $u_t$ 的材料导数。

</div>

<div data-mb-exercise="ch56-ex02">

**练习 56.2。** 在同一个固定加权环境中，设两个满足本章条件的区域有 $\overline{D_1}\subset D_2$，且 $D_2\setminus\overline{D_1}$ 非空。用能量表达式证明 $\mathcal T_f(D_1)<\mathcal T_f(D_2)$，不使用最大值原理。

</div>

<div data-mb-exercise="ch56-ex03">

**练习 56.3。** 在 Euclidean 球上取光滑径向权重 $f(x)=F(|x|)$。求扭转函数的 $\partial_\nu u$，用它写出 $\frac{d}{dR}\mathcal T_f(B_R)$ 的一维积分表达，并核对 $F=0$。

</div>

<div data-mb-exercise="ch56-ex04">

**练习 56.4。** 在 Euclidean 空间中令 $f(x)=b x_1$，以速度 $e_1$ 平移区域。若 $f$ 固定在环境中，求加权刚度随时间的变化；若把权重改为 $f_t=f\circ\Phi_t^{-1}$（与区域一起运动），结果是否相同？用 (56.3) 写出固定权重时的边界积分恒等式。

</div>

<div data-mb-exercise="ch56-ex05">

**练习 56.5。** 在无权环境 $\mathbb R\times Y$ 中取 $D=(0,a)\times Y$，$Y$ 为连通闭黎曼流形，维数至少一。求扭转函数与刚度；让两个端面以各自的外法向速度 $p,q$ 平移，分别用刚度公式与 (56.3) 核对一阶变化。

</div>

[查看本章题解](SOLUTIONS.md#第五十六章)
