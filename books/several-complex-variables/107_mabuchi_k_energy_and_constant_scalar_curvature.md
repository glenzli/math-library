# 第一百零七章　Mabuchi K-能量与常标量曲率方程

固定 Kähler 类之后，指定体积形式的问题可通过 Aubin–Mabuchi 能量来表达；但几何中还有一个自然的方程：寻找标量曲率均匀的度量。为构造相应的变分原理，需要把体积形式看作概率分布，引入相对于参考体积的熵，再加上一个含参考 Ricci 形式的混合能量。下面直接计算这三个量的一阶导数，看到体积的对数变化怎样恰好与 Ricci 曲率相连，并从中读出常标量曲率方程。

## 107.1　固定类中的平均标量曲率

沿用上一章的 $\mathcal H_\omega$、$V$，令 $\omega_\varphi=\omega+\mathcal D\varphi$。在第一百零四章定义的归一化下 $\rho_\varphi=\rho_{\omega_\varphi}=-\mathcal D\log\det(g_\varphi)$。定义此处的标量曲率函数
$$
                  S_\varphi=\operatorname{tr}_{\omega_\varphi}\rho_\varphi.
$$
这里采用复迹约定，即
$$
                    S_\varphi\,\omega_\varphi^n
                          =n\,\rho_\varphi\wedge\omega_\varphi^{n-1}.
\tag{107.1}
$$
与某些实 Riemann 度量标量曲率定义可能相差固定常数，但是否为常数的性质不受影响。记平均值
$$
                  \bar S=\frac nV\int_X\rho_\omega\wedge\omega^{n-1}.
$$
由于 (104.4) 说明 $\rho_\varphi$ 与 $\rho_\omega$ 相差精确形式，而 $\omega_\varphi$ 与 $\omega$ 也同类，Stokes 定理逐个替换闭形式因子得到
$$
               \frac1V\int_X S_\varphi\,\omega_\varphi^n=\bar S.
\tag{107.2}
$$
这说明固定类中真正需要方程要求的是 $S_\varphi=\bar S$，而不是随意指定一个常数。若 $\rho_\varphi=\lambda\omega_\varphi$，则 $S_\varphi=n\lambda$，所以 Kähler–Einstein 度量必有常标量曲率；不应一般性地反向推断。

## 107.2　相对体积熵的导数

记正函数 $f_\varphi=\omega_\varphi^n/\omega^n$，由 (104.1)，$\int_X f_\varphi\omega^n/V=1$。定义相对熵
$$
                 H(\varphi)=\frac1V\int_X\log f_\varphi\,\omega_\varphi^n
                        =\frac1V\int_X f_\varphi\log f_\varphi\,\omega^n.
\tag{107.3}
$$
因为实函数 $x\log x-x+1$ 对 $x>0$ 非负且仅 $x=1$ 时为零，积分得 $H(\varphi)\ge0$，等号恰在 $f_\varphi=1$（先得几乎处处，再用连续性）。这时两种归一化体积概率测度相同。

对光滑势路径 $\varphi_t$，记 $\omega_t=\omega_{\varphi_t}$、$f_t=\omega_t^n/\omega^n$、$\rho_t=\rho_{\omega_t}$。体积微分给
$$
            \frac d{dt}(f_t\omega^n)=
                               n\mathcal D\dot\varphi_t\wedge\omega_t^{n-1}.
$$
熵的微分为 $V^{-1}\int_X(1+\log f_t)\dot f_t\omega^n$，其中来自常数 $1$ 的积分为 $\frac d{dt}\int_X\omega_t^n/V=0$。对其余项作空间分部积分，并用 (104.4)，得到
$$
 \begin{aligned}
        \frac{d}{dt}H(\varphi_t)
        &=\frac nV\int_X\log f_t\,\mathcal D\dot\varphi_t
                                              \wedge\omega_t^{n-1}\\
        &=\frac nV\int_X\dot\varphi_t\,\mathcal D\log f_t
                                              \wedge\omega_t^{n-1}\\
        &=\frac nV\int_X\dot\varphi_t\,(\rho_\omega-\rho_t)
                                              \wedge\omega_t^{n-1}.
 \end{aligned}
\tag{107.4}
$$
其中 $\rho_t$ 是当前 Kähler 形式的 Ricci 形式，不是参考度量的固定张量。

## 107.3　带闭形式的混合能量

对任意固定闭实 $(1,1)$ 形式 $\chi$（未必正），定义
$$
             E_\chi(\varphi)=\frac1V\sum_{j=0}^{n-1}
                    \int_X\varphi\,\chi\wedge
                                  \omega_\varphi^j\wedge\omega^{n-1-j}.
\tag{107.5}
$$
这是第一百零五章能量的混合变体，本式刻意不除以 $n$，以简化下面的曲率变分公式。令 $J_j(t)=\int_X\dot\varphi_t\,\chi\wedge\omega_t^j\wedge\omega^{n-1-j}$。与 (105.2) 同样，求导后将 $\mathcal D$ 从 $\dot\varphi_t$ 移回 $\varphi_t$，$(1,1)$ 形式 $\chi$ 与其他因子均闭，故得到
$$
           V\frac d{dt}E_\chi(\varphi_t)=
                 \sum_{j=0}^{n-1}J_j+\sum_{j=1}^{n-1}j(J_j-J_{j-1})
                 =nJ_{n-1}.
$$
所以其一阶变分为
$$
              \frac d{dt}E_\chi(\varphi_t)=
                    \frac nV\int_X\dot\varphi_t\,\chi\wedge\omega_t^{n-1}.
\tag{107.6}
$$
这里不需要 $\chi$ 正；闭性足以保证积分分部和混合体积等式。加入任意常数 $c$ 后，
$$
          E_\chi(\varphi+c)-E_\chi(\varphi)
                         =\frac{nc}{V}\int_X\chi\wedge\omega^{n-1},
\tag{107.7}
$$
因为各混合积分中 $\omega_\varphi$ 皆可换为同类的 $\omega$。

## 107.4　K-能量的临界方程

按上述归一化定义 Mabuchi K-能量：
$$
                       \mathcal M(\varphi)
                              =H(\varphi)+\bar S E(\varphi)-E_{\rho_\omega}(\varphi).
\tag{107.8}
$$
它在零势的值为零，且不随势加入常数而变化：熵不变，$\bar S E$ 的变化为 $c\bar S$，由 (107.7)，$E_{\rho_\omega}$ 的变化也为 $c\bar S$。

现在把 (107.4)、(105.2) 和 (107.6) 代入，含固定 $\rho_\omega$ 的两项相消，只剩
$$
                    \frac d{dt}\mathcal M(\varphi_t)
                      =\frac1V\int_X \dot\varphi_t
                                       (\bar S-S_{\varphi_t})\,\omega_t^n,
\tag{107.9}
$$
其中用了 (107.1)。因此 $\varphi$ 是 $\mathcal H_\omega$ 内的光滑临界点，当且仅当 $S_\varphi\equiv\bar S$：若所有方向 $h$ 的变分均为零，特取 $h=\bar S-S_\varphi$，即得其平方对正体积的积分为零；反之常标量曲率使任意变分为零。

这建立了常标量曲率 Kähler 度量（cscK 度量）的变分原理，但还没有推出临界点的存在、全局极小性或在非光滑测地线上的凸性。那些更深的问题在后续研究中与 K-稳定性、弱测地线以及能量的适当性联系紧密，需要另外的定理。本章只使用并证明了光滑范畴的一阶变分。

一个特殊且可直接判断的例子是 $\rho_\omega=0$（参考度量 Ricci 平坦），此时 $\bar S=0,\ E_{\rho_\omega}=0$，故 $\mathcal M=H\ge0$。零势取得最小值 $0$；任何取此最小值的势都有 $\omega_\varphi^n=\omega^n$，由定理 104.1 得 $\varphi$ 是常数。一般的参考曲率非零时，不能仅用熵的非负性来推断整个 K-能量非负。

## 习题

<div data-mb-exercise="ch107-ex01">

**练习 107.1。** 若 $\rho_\varphi=\lambda\omega_\varphi$，证明其标量曲率常数为 $n\lambda$，并给出 $\lambda$ 与固定类平均标量曲率的关系。

</div>

<div data-mb-exercise="ch107-ex02">

**练习 107.2。** 用实函数 $x\log x-x+1$ 的凸性单独证明相对熵 (107.3) 非负，且只有在 $\omega_\varphi^n=\omega^n$ 时取零。

</div>

<div data-mb-exercise="ch107-ex03">

**练习 107.3。** 令 $\chi=\omega$，将 $E_\omega$ 和 $E$ 的两个定义直接对比，求 $E_\omega$ 与 $(n+1)E$ 之差。再通过 (105.2)、(107.6) 验证差值的导数。

</div>

<div data-mb-exercise="ch107-ex04">

**练习 107.4。** 在复维 $n=1$ 时，写出 $E_{\rho_\omega}$ 的显式表达，并验证 K-能量的常数平移不变性。

</div>

<div data-mb-exercise="ch107-ex05">

**练习 107.5。** 从 (107.9) 证明，在 Ricci 平坦的参考度量下所有常数势确为临界点；再结合熵非负证明它们是全局极小点。这个论证是否可以原样说明任意参考度量下的零势也是极小点？

</div>

[本章习题解答](SOLUTIONS.md#第一百零七章)
