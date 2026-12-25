# 第一百零九章　Kähler–Ricci 流的势方程和比较原理

上一章研究固定度量附近的曲率线性化，而 Ricci 流则让度量按自身的曲率连续演化。在 Kähler 情形，若恰当选取归一化常数，使演化保持参考 Kähler 类，整个张量方程便可以归约为一个关于标量势的抛物型非线性方程。这样的归约不仅可以看清固定点，也使复 Hessian 的矩阵单调性真正进入时间比较原理，从而在已经存在光滑解的时间区间内得到唯一性和速度控制。

## 109.1　在固定 Kähler 类中写势演化

设 $X$ 为紧连通 Kähler 流形，参考形式为 $\omega$，归一化 Ricci 形式为 $\rho_\omega$。假设有实数 $\lambda$，使 $[\rho_\omega]=\lambda[\omega]$ 于实 de Rham 上同调。由第六十八章的 $dd^c$ 引理，可以选一个实光滑函数 $F$ 满足
$$
                         \rho_\omega-\lambda\omega=\mathcal D F .
\tag{109.1}
$$
选定 $F$ 只差一个常数；例如可以指定 $\int_Xe^F\omega^n=V$（加入恰当常数）。考虑归一化的 Kähler–Ricci 流
$$
                          \frac{\partial}{\partial t}\omega_t
                                       =-\rho_{\omega_t}+\lambda\omega_t ,
                                     \qquad\omega_0=\omega .
\tag{109.2}
$$
这里采用 (104.4) 的 Ricci 归一化与 $\mathcal D$，不与另一种度量张量/时间尺度习惯混淆。

由 Ricci 形式的差值为精确形式，任何这样的光滑 Kähler 解的同调类满足 $\frac d{dt}[\omega_t]=-[\rho_\omega]+\lambda[\omega_t]$，初始类为 $[\omega]$；由 (109.1) 和这个有限维线性方程，得 $[\omega_t]=[\omega]$。因此每一时刻可以用参考势表示，可以在光滑时间路径中作相应的光滑选择：具体地，以迹 Laplace 方程选零平均势，在固定参考算子上应用 Green 算子，第六十六章的椭圆 Hodge 理论保证此线性逆保持光滑参数；该势给原来的精确 $(1,1)$ 形式，因为 $dd^c$ 引理已保证存在，且零平均势唯一。

记 $\omega_t=\omega_{\varphi_t}$。将 (104.4) 和 (109.1) 代进 (109.2)，得
$$
                 \mathcal D\left(
                  \partial_t\varphi_t-
                     \log\frac{\omega_{\varphi_t}^n}{\omega^n}
                     -\lambda\varphi_t+F\right)=0 .
$$
所以括号中只是一个时间函数 $b(t)$。给 $\varphi_t$ 加仅依赖时间的函数 $a(t)$，括号即增加 $a'(t)-\lambda a(t)$。解一元线性方程 $a'-\lambda a=-b(t)$、$a(0)=0$，即可使括号为零而不改变任何时刻的度量。因而可选势的规范，使它满足
$$
           \partial_t\varphi_t=
                         \log\frac{\omega_{\varphi_t}^n}{\omega^n}
                                    +\lambda\varphi_t-F,\qquad \varphi_0=0 .
\tag{109.3}
$$
反过来，只要 (109.3) 的光滑解始终严格保持 $\omega_{\varphi_t}>0$，对它应用 $\mathcal D$ 就得 (109.2)。

## 109.2　抛物型性质和比较

由 (108.2)，(109.3) 右端对势变化 $h$ 的线性化是 $\Delta_\varphi h+\lambda h$。复 Laplace 算子在最值点具有通常的符号，且度量严格正时主部空间二阶椭圆，因此 (109.3) 是前向抛物型方程。这里不证明解存在性，只对给定的光滑严格正解使用以下比较论证。

**定理 109.1。** 设 $\varphi,\psi$ 是同一个 (109.3) 型方程（同一 $\omega,\lambda,F$）在闭时间区间 $[0,T]$ 上的光滑严格正解，允许不同初值。若 $\varphi_0\le\psi_0$，则 $\varphi_t\le\psi_t$ 对每个 $t\in[0,T]$ 成立。尤其相同初值给相同的规范势解。

**证明。** 令 $w=\varphi-\psi$，则
$$
      \partial_t w=\log\frac{\omega_\varphi^n}{\omega_\psi^n}
                                                   +\lambda w.
$$
取 $\epsilon>0$，设 $v(t,x)=e^{-\lambda t}w(t,x)-\epsilon t$。若 $v$ 在紧集 $[0,T]\times X$ 上有正最大值，由初值非正知最大值发生在 $t>0$。固定该时刻，在空间最大点的 Hessian 满足 $\mathcal Dw\le0$，所以 $\omega_\varphi\le\omega_\psi$ 于该点，二者均严格正。由第八十四章的矩阵行列式单调性，$\log(\omega_\varphi^n/\omega_\psi^n)\le0$。故在最大点
$$
          \partial_t v=e^{-\lambda t}(\partial_t w-\lambda w)-\epsilon
                                                  \le-\epsilon<0.
$$
而在内部时间最大点，时间导数为零；若最大点位于 $t=T$，左导数仍应非负。两种情况均矛盾。故 $e^{-\lambda t}w\le\epsilon t$，令 $\epsilon\downarrow0$ 得 $w\le0$。若初值相等，交换双方法即得唯一性。证毕。

实际上，若初值差的上确界为 $C$，将比较路径 $\psi_t$ 加 $Ce^{\lambda t}$，它仍解同一规范方程（空间形式不变，新增时间导数恰为 $\lambda Ce^{\lambda t}$），从而
$$
                \sup_X(\varphi_t-\psi_t)
                      \le e^{\lambda t}\sup_X(\varphi_0-\psi_0).
\tag{109.4}
$$
交换角色，再得到一致范数差的同样上界。

## 109.3　演化速度与固定点

令 $u_t=\partial_t\varphi_t$，对 (109.3) 再求一次时间导数，利用 (108.2)，得
$$
                     \partial_t u_t=\Delta_{\varphi_t}u_t+\lambda u_t.
\tag{109.5}
$$
故 $v_t=e^{-\lambda t}u_t$ 满足带时变系数的热方程 $\partial_t v_t=\Delta_{\varphi_t}v_t$。在固定的光滑存在区间内，最大原理（同样可先减 $\epsilon t$ 排除超过初值上界的正极值）给
$$
             \inf_X u_0\le e^{-\lambda t}u_t(x)\le\sup_X u_0,
                                        \qquad x\in X.
\tag{109.6}
$$
若 $\varphi_0=0$，则 $u_0=-F$，所以这里的上下界完全由给定参考函数决定。

另一方面直接对 (109.2) 取体积微分，
$$
                    \partial_t\log\frac{\omega_t^n}{\omega^n}
                                     =-S_{\varphi_t}+n\lambda,
\tag{109.7}
$$
其中 $S_{\varphi_t}$ 采用第107章的复迹归一化。这展示了曲率在体积密度变化中的作用。

度量的固定点满足 $\rho_{\omega_\varphi}=\lambda\omega_\varphi$，也就是 Kähler–Einstein 方程。由 (104.4) 及 (109.1)，任意这样的固定点满足 $\mathcal D(\log f_\varphi+\lambda\varphi-F)=0$，因此括号为常数。在能够调整常数势的规范中，可以进一步得到静态势方程；当 $\lambda=0$ 时，若 $F$ 已归一化使 $\int_Xe^F\omega^n=V$，由总质量可知该常数必为零。当 $\lambda\ne0$ 时直接给势加适当常数也可令其为零。

以上比较、速度控制及固定点识别仅使用已经存在的光滑严格正解。流的短时存在、长期存在以及收敛到 Kähler–Einstein 度量的问题，还需要独立的抛物估计与几何条件；这些结论没有从 (109.6) 的零阶速度估计自动得到。

## 习题

<div data-mb-exercise="ch109-ex01">

**练习 109.1。** 若参考度量满足 $\rho_\omega=\lambda\omega$，选择 $F=0$，直接验证 $\varphi_t\equiv0$ 是规范势方程的解，并用定理 109.1 证明它是该初值下唯一的光滑严格正解（在任意共同存在区间内）。

</div>

<div data-mb-exercise="ch109-ex02">

**练习 109.2。** 若 $\psi_t$ 满足 (109.3)，直接证明 $\varphi_t=\psi_t+Ce^{\lambda t}$ 仍解同一方程。说明为什么两者虽势不同、但对应度量始终相同。

</div>

<div data-mb-exercise="ch109-ex03">

**练习 109.3。** 若两个规范势解的初值一致范数差至多为 $d\ge0$，由 (109.4) 推出时间 $t$ 的一致范数差至多 $de^{\lambda t}$。比较 $\lambda<0,\lambda=0,\lambda>0$ 时这种上界的变化。

</div>

<div data-mb-exercise="ch109-ex04">

**练习 109.4。** 当 $\lambda=0$ 且 $\varphi_0=0$ 时，利用 (109.6) 证明 $-t\sup_XF\le\varphi_t\le-t\inf_X F$。

</div>

<div data-mb-exercise="ch109-ex05">

**练习 109.5。** 利用 (109.7) 和第107章固定类平均标量曲率公式，核验 (109.2) 的总体积在时间上不变（假设 (109.1) 成立）。

</div>

[本章习题解答](SOLUTIONS.md#第一百零九章)
