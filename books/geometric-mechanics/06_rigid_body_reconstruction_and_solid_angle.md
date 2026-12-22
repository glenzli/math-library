# 第六章　体动量绕一圈，空间中的刚体转了多少

第五章算的是体动量在球面上回到原点所需的时间，不是刚体在空间回到原姿态的时间。两者之间还差一个绕空间角动量的转角。转角的公式除了能量和周期给出的动力项，还含体动量在球面上围出的面积。这个区别可以从一个随球面点转动的局部标架直接算出。如果净角不是整圈的有理倍数，约化轨道虽每次准时折返，完整姿态却永不精确循环。

## 6.1 回到同一个体动量，还余下一个角度

沿用第四、五章的约定：$R$ 将体分量化为空间分量，$\dot R=R\widehat\omega$；体动量 $m=I\omega$，空间动量 $\mu=Rm$ 守恒。记
$$
r=|\mu|=|m|>0,\qquad u=m/r,\qquad n=\mu/r,\qquad
E=\tfrac12m\cdot\omega .
$$
体向量 $u(t)$ 在单位球面上动，而 $Ru=n$ 是固定的空间向量。假如 $u(T)=u(0)$，$R(T)R(0)^{\mathsf T}$ 便固定 $n$，所以是绕 $n$ 的一个旋转。按右手方向规定正角，记这个净转角为 $\Delta\alpha$，它自然只确定到模 $2\pi$。

在球面某开半球上取光滑的单位切向量 $a(u)$，令 $b(u)=u\times a(u)$。这样的标架可以显式构造：设半球中心为 $w$，取与 $w$ 垂直的固定单位向量 $c$，把 $c$ 投影到 $u^\perp$ 再归一化；$u$ 不是 $\pm c$，所以分母不为零。空间固定取一对单位正交向量 $e,e'$，使 $e'=n\times e$。于是 $Ra$ 在平面 $n^\perp$ 中的连续角坐标 $\alpha$ 可取为
$$
Ra=\cos\alpha\,e+\sin\alpha\,e',\qquad
Rb=-\sin\alpha\,e+\cos\alpha\,e'.
$$
沿时间区间取一个连续实值角，而不在穿过 $\pi$ 时将它强行折回。特别是在 $u$ 返回初值时，两端使用同一个体切标架；此时 $\alpha(T)-\alpha(0)$ 模 $2\pi$ 就是刚体的净转角。

## 6.2 一部分由角速度给出，一部分由球面面积给出

在选定半球上定义一形式 $\kappa=b\cdot da$；球面向外的面积形式记为 $\sigma_u(v,w)=u\cdot(v\times w)$，其中 $v,w$ 切于球面。

**定理 6.1（半球内周期的重建相位）。** 设自由刚体的非恒定 $u(t)$ 在时间 $T$ 内恰走过一条简单闭曲线 $\Gamma$ 并返回初值，曲线在一个开半球内。令 $\mathcal A(\Gamma)$ 为该半球内所围区域的**有向面积**：当沿轨迹方向走，使曲线取该区域相对向外面积形式的正向边界时记正，否则记负。则
$$
\Delta\alpha\equiv \frac{2ET}{r}-\mathcal A(\Gamma)\pmod{2\pi}.
\tag{6.1}
$$
面积在单位球面上计算。第五章的每条普通能级轨道都满足所需的半球条件；中间分界上的异宿轨不是周期轨道。

**证明。** 对 $Ra$ 求导，与 $Rb$ 作内积，得到
$$
\dot\alpha=b\cdot(\omega\times a+\dot a)
=\omega\cdot u+\kappa_u(\dot u).
$$
第一项恒为 $m\cdot\omega/r=2E/r$。为算 $\kappa$ 的环积分，给球面切向量 $du$ 的两个分量记作 $\eta_a=a\cdot du,\ \eta_b=b\cdot du$。对 $a,b,u$ 的正交关系求微分可得
$$
da=b\,\kappa-u\,\eta_a,\qquad db=-a\,\kappa-u\,\eta_b .
$$
因此
$$
d\kappa=\sum_{j=1}^3 db_j\wedge da_j
=\eta_b\wedge\eta_a=-\sigma .
$$
用球面 Stokes 公式，$\int_\Gamma\kappa=-\mathcal A(\Gamma)$。积分 $\dot\alpha$ 就得到式（6.1）。证毕。

第一项是**动力项**：在本模型里只依赖能量和经过时间。第二项是**几何项**：反转球面曲线的走向会换它的符号，不能拿无符号的面积代替。若改选切标架，相位的中间读数变了，式（6.1）中的净空间旋转没有变。更一般的刚体相位讨论可读 Montgomery 的[原文](https://people.ucsc.edu/~rmont/papers/rigid_body.pdf)。

## 6.3 两条可以独立核对的轨道

**例 6.2（自由对称陀螺的纬圈）。** 设 $I_1=I_2=I_\perp<I_3=I_\parallel$，且 $u_3=c$，$0<c<1$。由 $\dot u=r\,u\times I^{-1}u$，绕体第三轴的经度角速度为
$$
\dot\varphi=r c (I_\perp^{-1}-I_\parallel^{-1})>0 .
$$
故 $T=2\pi/\dot\varphi$，取北冠向外定向，$\mathcal A=2\pi(1-c)$。能量满足
$$
2E/r=r[(1-c^2)/I_\perp+c^2/I_\parallel]
      =r/I_\perp-c\dot\varphi ,
$$
所以净角为 $rT/I_\perp-2\pi$ 模 $2\pi$。也可从空间运动看：体对称轴的空间向量 $Re_3$ 随 $\mu/I_\perp$ 匀速进动，因为空间角速度 $R\omega=\mu/I_\perp+r c(I_\parallel^{-1}-I_\perp^{-1})Re_3$，沿 $Re_3$ 的部分对其导数无贡献。$T$ 时体动量已返回而 $Re_3$ 不平行于 $n$，由该向量的净转角便可核对整个刚体的净转角。

**命题 6.3（三轴普通轨道的面积积分）。** 沿用第五章的 $a_i$、$d_{ji}$ 及 $P_\lambda,Q_\lambda$。当 $a_1<\lambda<a_2$，取 $u_1>0$ 那条轨道，并按真实时间方向围成半球内区域。令
$$
k_\lambda(\theta)=P_\lambda^2\cos^2\theta+Q_\lambda^2\sin^2\theta.
$$
其有向面积为
$$
\mathcal A(\Gamma)=P_\lambda Q_\lambda
\int_0^{2\pi}\frac{d\theta}{1+\sqrt{1-k_\lambda(\theta)}}.
\tag{6.2}
$$

**证明。** 在 $u_1>0$ 的图上，$(u_2,u_3)$ 是有向坐标，面积形式为 $du_2\wedge du_3/u_1$。直接对 $u=(\sqrt{1-u_2^2-u_3^2},u_2,u_3)$ 取两个偏导并叉乘即可核对。轨道的投影是椭圆 $u_2=P_\lambda\cos\theta,\ u_3=Q_\lambda\sin\theta$。在 $(P_\lambda,0)$ 处，由式（5.2）有 $\dot u_3>0$，所以沿时间逆时针走，是椭圆内部的正向边界。内部用 $u_2=\rho P_\lambda\cos\theta,\ u_3=\rho Q_\lambda\sin\theta,\ 0\le\rho\le1$ 参数化，Jacobian 为 $\rho P_\lambda Q_\lambda$，$u_1=\sqrt{1-\rho^2 k_\lambda(\theta)}$。对 $\rho$ 积分，可得
$$
\int_0^1 \frac{\rho\,d\rho}{\sqrt{1-k\rho^2}}
=\frac{1}{1+\sqrt{1-k}},\qquad 0\le k<1.
$$
这里 $k_\lambda<1$ 来自低能级条件。代回即得式（6.2）。证毕。

第五章的周期积分和本章的面积积分，计算的是两件不同的事。它们代入式（6.1）后，才给出空间姿态能否在若干约化周期后回到原处的判据。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 在同一个半球上，用光滑实值角 $\chi(u)$ 把切标架换成 $a'=\cos\chi\,a+\sin\chi\,b$，并取 $b'=u\times a'$。核对新的 $\kappa'=b'\cdot da'=\kappa+d\chi$，解释同一闭轨的相位为何不变。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 在标准球坐标 $u=(\sin\theta\cos\varphi,\sin\theta\sin\varphi,\cos\theta)$ 上，取单位标架 $a=\partial_\theta u$，$b=(\sin\theta)^{-1}\partial_\varphi u$（$0<\theta<\pi$）。算 $\kappa$，并对固定 $0<\theta<\pi/2$ 的正向纬圈积分。为何这次得到的环积分和北冠负面积只在模 $2\pi$ 下相同？

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 在例 6.2 取 $r=1,I_\perp=2,I_\parallel=4,c=3/4$。分别计算约化周期、动力项和几何项，给出净旋转角在 $[0,2\pi)$ 的代表元，并用空间对称轴的进动公式核对。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 在式（6.2）中让 $\lambda\downarrow a_1$，从面积积分推得
$$
\mathcal A(\Gamma)=\frac{\pi(\lambda-a_1)}{\sqrt{d_{21}d_{31}}}
                   +O((\lambda-a_1)^2).
$$
解释一阶项为何和投影椭圆的平面面积相同。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 设 $u$ 的最小正周期为 $T$，第一周期空间净旋转为 $Q$。证明 $R(t+T)=QR(t)$。若 $\Delta\alpha/(2\pi)$ 模整数等于既约分数 $p/q$，求完整姿态的最小正周期；若这个比值无理，说明为何姿态从不精确回到原点。

</div>
