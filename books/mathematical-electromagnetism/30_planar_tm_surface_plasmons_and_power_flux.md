# 第三十章　没有高折射率波导，金属和介质的接缝为什么也能留住光

前面高折射率薄层的导模依靠两道界面约束。金属和介质却可以只有一道平面界面，电磁场在两侧都向远处衰减，同时沿接缝传播。关键不是把金属当成理想镜面，而是它在某一频段的实介电常数为负；TM 界面条件恰好用到这个变号。本章从两条切向连续条件求出表面模存在的范围，再核对一个容易忽略的事实：虽然整体向前送能，金属一侧的局部功率流却在向后。

## 30.1　为什么只有会用到介电常数符号的偏振能接起来

取 $z>0$ 为无损介质、相对介电常数 $\epsilon_d>0$，$z<0$ 为理想无损色散介质，其相对介电常数在所考察的角频率 $\omega>0$ 处为实数 $\epsilon_m\ne0$。两侧相对磁导率均为一，没有额外外加面电荷或面电流；材料响应计入 $\epsilon$。设沿 $x$ 方向的公共因子为 $e^{i\beta x-i\omega t}$，$\beta>0$ 为实，$k_0=\omega/c$。对 TM 模式，只保留磁场分量 $H_y=H(z)$。由 Maxwell 方程，
$$
     E_x=\frac{H'}{i\omega\epsilon_0\epsilon},\qquad
     E_z=-\frac{\beta H}{\omega\epsilon_0\epsilon},\qquad
     H''=(\beta^2-\epsilon k_0^2)H .
\tag{30.1}
$$
此处 $\epsilon_0$ 为真空介电常数、$\epsilon$ 为当前介质的相对值。取 $\kappa_j=\sqrt{\beta^2-\epsilon_j k_0^2}>0$，衰减场分别为 $H_0e^{-\kappa_d z}$ 与 $H_0e^{\kappa_m z}$。相同的 $H_0$ 来自切向磁场连续；切向电场连续还要求
$$
                    \frac{\kappa_d}{\epsilon_d}
                         +\frac{\kappa_m}{\epsilon_m}=0 .
\tag{30.2}
$$
法向电位移条件也由 (30.1) 自动满足，因为 $\epsilon_0\epsilon E_z=-\beta H/\omega$。对 TE 偏振，相应的切向条件是电场幅度和其导数都连续（两侧磁导率相同），只会给出 $-\kappa_d=\kappa_m$，所以不能用两侧同时衰减的场构成 TE 表面模。

## 30.2　介电常数为负还不够，绝对值也要足够大

**定理 30.1（平面界面的无损 TM 表面模）。** 在上述假设下，固定 $\omega>0$，非零的双侧指数衰减 TM 模存在，当且仅当 $\epsilon_m<-\epsilon_d$。若存在，正的平行波数唯一且满足
$$
           \beta^2=k_0^2\,\frac{\epsilon_m\epsilon_d}{\epsilon_m+\epsilon_d}
                          > k_0^2\epsilon_d .
\tag{30.3}
$$

**证明。** (30.2) 先要求 $\epsilon_m<0$。写 $m=-\epsilon_m>0$、$d=\epsilon_d$，则需 $\kappa_m/m=\kappa_d/d$。将二者平方，利用各自的平方根定义，得到 $(m-d)\beta^2=k_0^2dm$，因此 $m>d$。反过来若 $m>d$，由 (30.3) 得 $\beta^2> d k_0^2$，所以两侧 $\kappa_j$ 均为严格正数；平方后的等式可取正平方根，恢复 (30.2)。于是构造确实成立，并未在平方时多保留符号错误的根。$\square$

在无损 Drude 模型 $\epsilon_m(\omega)=\epsilon_\infty-\omega_p^2/\omega^2$ 中，若 $\epsilon_\infty>0$、$\omega_p>0$，则存在频带是
$$
        0<\omega<\omega_{\rm sp}:=\frac{\omega_p}{\sqrt{\epsilon_\infty+d}} .
$$
在这段范围 $\beta(\omega)$ 严格增加：$\beta^2=(\omega^2/c^2)d[1+d/(m-d)]$，两个正因子随 $\omega$ 增加。低频时 $\beta/(\omega/c)\to\sqrt d$，贴近介质中的光线 $\beta=\sqrt d\,k_0$；此时 $\kappa_d$ 很小，场在介质侧拖着长尾。反之 $\omega\uparrow\omega_{\rm sp}$ 时 $m-d\downarrow0$，波数在该理想模型中趋于无穷：
$$
       \omega_{\rm sp}-\omega\sim
          \frac{\omega_{\rm sp}^3d^2}{2c^2(\epsilon_\infty+d)\,\beta^2}.
\tag{30.4}
$$
这是由 $m-d\sim 2(\epsilon_\infty+d)(\omega_{\rm sp}-\omega)/\omega_{\rm sp}$ 得到的局部、无阻尼结果。不把它解释成真实金属必然能支持任意短的波长。含滞后的经典平面表面模可见 [Economou 的分析](https://doi.org/10.1103/PhysRev.182.539)。

## 30.3　同一个模可以在两侧向不同方向送能

对谐波场，时间平均的功率流为 $\tfrac12\operatorname{Re}(\mathbf E\times\overline{\mathbf H})$。沿接缝的分量由 (30.1) 给
$$
               S_x(z)=\frac{\beta|H(z)|^2}{2\omega\epsilon_0\epsilon}.
$$
所以介质一侧为正，金属一侧为负。跨两侧积分，单位横向宽度的净功率为
$$
             \Pi=\frac{\beta|H_0|^2}{4\omega\epsilon_0}
                     \left(\frac1{d\kappa_d}-\frac1{m\kappa_m}\right)>0 .
\tag{30.5}
$$
用 $\kappa_m/\kappa_d=m/d$ 可见，反向功率的绝对值只是正向功率的 $d^2/m^2$ 倍，严格小于一。趋近表面等离激元频率时这两部分接近抵消，不能用任何单侧的局部符号代表整个模式。这一步比较的是场的 Poynting 功率，不使用把负介电常数当成无色散储能系数的做法。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　导数究竟要不要除以介电常数。** 由时间约定 $e^{-i\omega t}$ 下的 Maxwell 两条旋度方程推导 (30.1)，然后同时检查切向电场和法向电位移的拼接。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　为什么不能从平方关系接出假根。** 检查 $\epsilon_m=-\epsilon_d$、$-\epsilon_d<\epsilon_m<0$ 和 $\epsilon_m>0$ 三种情形。分别指出是哪个条件排除双侧衰减的表面模。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　低频的介质尾巴有多长。** 用无损 Drude 模型求 $\kappa_d$ 在 $\omega\downarrow0$ 时的领先式，并比较介质侧穿透长度与沿面波长随 $\omega$ 发散的阶数。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　一对给定介电常数下的功率账。** 取 $\epsilon_d=2,\epsilon_m=-8$。求 $\beta/k_0,\kappa_d/k_0,\kappa_m/k_0$，并给金属逆向功率相对于介质正向功率的绝对比例。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　为什么普通的入射平面波不能直接匹配。** 若从上半空间入射一束在其中能传播的平面波，证明其切向波数达不到 (30.3)。只讨论理想平直界面的切向匹配，不把频率相同当成波数也相同。

</div>

[查看习题解答](SOLUTIONS.md#第三十章)
