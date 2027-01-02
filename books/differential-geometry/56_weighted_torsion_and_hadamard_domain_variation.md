# 第五十六章　把边界向外推一点，里面的总温度怎样变化

加权扭转函数是具有固定源项和齐次 Dirichlet 边界条件的椭圆方程解，扭转刚度为该函数的加权积分。本章研究光滑域变形下扭转刚度的一阶变化。通过把变动区域拉回固定的函数空间，导出形状导数的 Hadamard 边界积分公式，并辨明固定环境权重与随变形运输权重的区别。

## 56.1 把变化的区域拉回一个固定区域

设 $(X^n,g)$ 是无边界的光滑黎曼流形，$n\ge2$，$f\in C^\infty(X)$。令 $D\subset X$ 是连通相对紧开集，满足 $D=\operatorname{int}\overline D$，且其闭包为带非空光滑边界 $\Sigma$ 的紧流形。使用第五十三章的加权测度 $d\mu=e^{-f}dV_g$、边界测度 $d\sigma_f=e^{-f}dS_g$、算子 $L_f$ 与外法向 $\nu$。本章保持环境的 $g,f$ 固定。

取光滑紧支撑向量场 $V$，令 $\Phi_t$ 为其流，$D_t=\Phi_t(D)$。记 $\rho=\langle V,\nu\rangle$、$V_T=V-\rho\nu$（两者只在 $\Sigma$ 上使用）。定义内部和边界加权散度为
$$
 \operatorname{div}_f V=\operatorname{div}V-\langle\nabla f,V\rangle,\qquad
 \operatorname{div}_{\Sigma,f}W=\operatorname{div}_\Sigma W
                                 -\langle\nabla_\Sigma f,W\rangle
$$
（$W$ 为切向场）。给定固定函数 $u,v\in H^1(D)$，沿流将其运输到 $D_t$，定义固定函数空间上的下列型：
$$
 \begin{aligned}
 a_t(u,v)&=\int_{D_t}\langle\nabla(u\circ\Phi_t^{-1}),
                         \nabla(v\circ\Phi_t^{-1})\rangle\,d\mu,\\
 b_t(u,v)&=\int_{\partial D_t}
            (\operatorname{Tr}u\circ\Phi_t^{-1})(\operatorname{Tr}v\circ\Phi_t^{-1})\,d\sigma_f,
 & \ell_t(u)&=\int_{D_t}u\circ\Phi_t^{-1}\,d\mu .
 \end{aligned}
$$
用撇号表示在 $t=0$ 处的导数。积分拉回 $D$ 后，加权体测度因子的导数为 $\operatorname{div}_f V$：普通体积因子的导数来自度量变分 $\mathcal L_V g$ 的半迹，权重因子的导数为 $-V(f)$。对于边界，度量变分在切空间上取迹，$\sum_i\langle\nabla_{e_i}V,e_i\rangle=\operatorname{div}_\Sigma V_T+\rho H_{\partial D}$，再减去 $V(f)$ 得到 $\operatorname{div}_{\Sigma,f}V_T+H_f\rho$，其中 $H_f=H_{\partial D}-\partial_\nu f$。因此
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
第一式的后两项来自逆度量的导数：若 $g_t=\Phi_t^*g$，则 $(g_t^{-1})'=-g^{-1}(\mathcal L_Vg)g^{-1}$。由于系数及其 $t$ 导数在紧闭包上一致光滑，三式对光滑函数的计算可推广为各型在相应算子范数下的导数；边界项使用迹的连续性。特别地，取固定函数 $u=1$，得 $\mu(D_t)'|_0=\int_\Sigma \rho\,d\sigma_f$。

这里的体积变分由固定环境的加权 Jacobian 产生：$\Phi_t^*(e^{-f}dV_g)=e^{-f\circ\Phi_t}dV_{\Phi_t^*g}$。若权重与区域一同运输，则权重拉回因子不同，不能直接采用 (56.1) 中同一加权散度项。

## 56.2 解的变化为何在能量导数中抵消

令 $U_t$ 为 $D_t$ 上零 Dirichlet 边界条件的加权扭转函数：
$$
 -L_f U_t=1,\qquad U_t|_{\partial D_t}=0 .
$$
称 $\mathcal T_f(D_t)=\int_{D_t}U_t\,d\mu$ 为加权扭转刚度。令 $u_t=U_t\circ\Phi_t$，则弱方程是 $a_t(u_t,v)=\ell_t(v)$（$v\in H^1_0(D)$）。由 (54.1) 的零迹情形，以及小 $t$ 下拉回能量与 $a_0$ 一致等价，Riesz 定理给出唯一 $u_t$。光滑齐次 Dirichlet 椭圆正则性给 $U_t$ 光滑至边界，故后面可以对 $U_0$ 使用普通散度公式。

把 $a_t$ 看成从 $H^1_0(D)$ 到其对偶的算子 $A_t$；逆在小 $t$ 下有统一范数界，且由 $A_t^{-1}-A_0^{-1}=A_t^{-1}(A_0-A_t)A_0^{-1}$ 知它们在算子范数中连续。恒等式

具体地，$a_0$ 在零迹空间上强制；小 $t$ 时光滑拉回系数的统一正性保持这一性质。因而 $A_t$ 的逆一致有界，且右端 $\ell_t$ 为连续线性泛函。该论证不依赖于扭转解在移动坐标中的逐点可微性。
$$
 u_t-u_0=A_t^{-1}\big[\ell_t-\ell_0-(A_t-A_0)u_0\big]
$$
与 (56.1) 给出 $u_t$ 在 $H^1_0(D)$ 中的可微性。写 $u=u_0=U_0$。因为用 $u_t$ 测试弱方程有 $\ell_t(u_t)=a_t(u_t,u_t)$，可将刚度写为 $2\ell_t(u_t)-a_t(u_t,u_t)$。求导时，两项含 $u'_0$ 的部分正好是 $2[\ell_0(u'_0)-a_0(u,u'_0)]=0$，所以

差商在 $H^1_0(D)$ 中收敛，且 $u'_0=A_0^{-1}(\ell'_0-A'_0u_0)$。这里是材料导数（拉回函数的导数），并非固定环境点处的 Euler 导数；式 (56.2) 不需先求解该导数。
$$
 \mathcal T_f(D_t)'|_0=2\ell'_0(u)-a'_0(u,u).
 \tag{56.2}
$$
等价地，扭转刚度为 $2\ell_t(v)-a_t(v,v)$ 在 $H^1_0(D)$ 上的最大值，因为该泛函与其最大值之差恰为 $-a_t(v-u_t,v-u_t)$。极大者关于函数变分的一阶导数为零，因而得到 (56.2) 中的抵消。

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
式 (56.3) 仅取决于法向速度，与 $V$ 在内部的延拓无关。任意光滑 $\rho$ 都可在边界法向坐标中延拓成紧支撑 $V$。一阶加权保体积的条件为 $\int_\Sigma\rho\,d\sigma_f=0$；故扭转刚度对所有此类变形的导数为零，当且仅当 $(\partial_\nu u)^2$ 在整个边界上为常数。必要性可取 $\rho$ 为该平方函数减去其边界均值。此准则仅为驻值条件，不判定极值类型。

任意给定的光滑边界法向速度可用边界的管状邻域及光滑截断延拓；其零均值条件只要求体积的一阶导数为零，不断言此自治流的体积在整个时间区间恒定。

在无权 Euclidean 球 $B_R$ 上，$u=(R^2-|x|^2)/(2n)$ 满足扭转方程及边值，$\partial_\nu u=-R/n$。记 $\omega_n$ 为单位球体积，径向积分得 $\mathcal T_0(B_R)=\omega_n R^{n+2}/[n(n+2)]$。若以速度 $1$ 增大半径，(56.3) 给出 $(R/n)^2(n\omega_nR^{n-1})=\omega_n R^{n+1}/n$，与直接求导结果相同。球满足上述一阶驻值条件；由此不能反推驻值区域必为球。若研究的量为边界特征值，而非固定源项决定的扭转刚度，则相应导数还包括边界归一化的变分。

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
