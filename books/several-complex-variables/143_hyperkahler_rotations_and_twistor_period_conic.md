# 第一百四十三章　超 Kähler 旋转与 twistor 周期二次曲线

超 Kähler 三元组不仅给出三个复结构。通过对四元数单位虚部作实旋转，可以在同一个度量和同一个底层流形上得到一整个球面的复结构；它们的全纯辛形式的二次上同调类划出一条显式的射影二次曲线。这里将这种几何旋转、辛形式的复线性条件以及周期向量的型别统一为可计算的三维向量代数。

## 143.1　单位球面上的复结构旋转

设 $(X,g,I,J,K)$ 是实维 $4m$ 的超 Kähler 流形，记三种平行 Kähler 形式为 $\omega_I,\omega_J,\omega_K$。对任意实向量 $a=(a_1,a_2,a_3)$，定义
$$
                 L_a=a_1 I+a_2 J+a_3 K,\qquad
                  \omega_a=a_1\omega_I+a_2\omega_J+a_3\omega_K .
$$
四元数关系给乘法律
$$
                      L_a L_b=-(a\cdot b)\operatorname{id}+L_{a\times b}
\tag{143.1}
$$
（先对标准基核对 $I^2=J^2=K^2=-1,IJ=K,JK=I,KI=J$，再双线性延拓）。特别地 $L_a^2=-|a|^2\operatorname{id}$。若 $|a|=1$，则 $L_a$ 为实复结构，并且关于 $g$ 正交：$L_a^*=-L_a$，所以 $L_a^*L_a=-L_a^2=1$。它平行，故由上一章的无挠性论证和 Newlander–Nirenberg 定理可积；其 Kähler 形式正是 $\omega_a$，由于平行而闭。

任意固定单位 $a$，取实单位向量 $b,c$，使 $(a,b,c)$ 为正定向的正交基。由 (143.1)，$(L_a,L_b,L_c)$ 是新的超 Kähler 三元组。对复结构 $L_a$ 的全纯辛形式为
$$
                                \sigma_a=\omega_b+i\omega_c .
\tag{143.2}
$$
若换另一个定向正交补基 $(b',c')$，它们相差一个二维旋转，$\sigma_a$ 只乘以一个模为 $1$ 的常数。因此 $\mathbb C\sigma_a$ 这条形式直线仅依赖 $a$，不依赖正交补基选择。

## 143.2　从球面坐标得到全纯辛形式的显式多项式

以复参数 $\zeta\in\mathbb C$ 对单位球作立体投影逆变换
$$
                         a(\zeta)=\frac{(1-|\zeta|^2,\,
                                    2\operatorname{Re}\zeta,\,
                                    2\operatorname{Im}\zeta)}
                                            {1+|\zeta|^2}.
\tag{143.3}
$$
可直接平方求和得 $|a(\zeta)|=1$，且 $\zeta=0$ 时 $a=(1,0,0)$，趋于无穷远时 $a=(-1,0,0)$。记 $\sigma=\omega_J+i\omega_K$。定义
$$
                              \Sigma_\zeta=\sigma-2\zeta\,\omega_I
                                                   -\zeta^2\bar\sigma .
\tag{143.4}
$$
在基 $(\omega_I,\omega_J,\omega_K)$ 下其复系数向量为
$$
                         b(\zeta)=(-2\zeta,\;1-\zeta^2,\;i(1+\zeta^2)).
$$
此处将实三维点积与叉积复双线性延拓到 $\mathbb C^3$。逐项核对可得
$$
                         b\cdot b=0,\qquad b\cdot a=0,\qquad
                                     b\times a=i b .
\tag{143.5}
$$
前两个式子直接代入求和（用 $2\operatorname{Re}\zeta=\zeta+\bar\zeta$、$2i\operatorname{Im}\zeta=\zeta-\bar\zeta$）。第三个式子也可逐项计算，或者这样看：在 $a$ 的复化正交平面内，叉乘 $b\mapsto b\times a$ 的特征值为 $\pm i$；非零各向同性向量 $b$ 必落在两个特征直线之一。因为 $b(\zeta)$ 处处非零（第二、三分量不能同时消失），符号在连通参数平面上连续、故恒定；在 $\zeta=0$，$b=(0,1,i)$，可直接算 $b\times(1,0,0)=(0,i,-1)=i b$。

将 (143.1) 复线性延拓，则 $L_b L_a=iL_b$，所以
$$
                          \Sigma_\zeta(L_a u,v)
                              =g(L_b L_a u,v)=i\Sigma_\zeta(u,v).
$$
由交错性第二槽位亦为复线性，故 $\Sigma_\zeta$ 是 $L_{a(\zeta)}$ 意义下的 $(2,0)$ 形式。它非零且平行；在 $a$ 的正交补平面中，$b$ 属于与 (143.2) 同一个特征直线，故 $\Sigma_\zeta$ 是某个非零复数乘 $\sigma_a$，从而是全纯非退化二形式。这样虽然 $a(\zeta)$ 本身依赖 $\bar\zeta$，全纯辛形式的选定代表却是关于 $\zeta$ 的多项式。参数趋于无穷时，除以 $\zeta^2$ 后得到 $-\bar\sigma$，与 $-I$ 的全纯辛形式直线一致。

## 143.3　紧流形的上同调三平面

现在假设 $X$ 紧连通。三个实形式均平行，因此是 de Rham 调和形式：平行性使外微分及伴随外微分均为零。三者的上同调类线性无关，因为任意实线性组合 $\omega_a$ 若代表零类，则它作为调和形式必恒零；而 $a\ne0$ 时 $L_a$ 可逆，$\omega_a$ 非零。故得到一个实三维上同调子空间
$$
            W=\operatorname{span}_{\mathbb R}\{[\omega_I],[\omega_J],[\omega_K]\}
                                         \subset H^2(X,\mathbb R).
$$
由 (143.4)，其复化射影平面 $\mathbb P(W_{\mathbb C})$ 中的全纯辛周期线为
$$
               \zeta\longmapsto[\sigma-2\zeta\,\omega_I-\zeta^2\bar\sigma].
\tag{143.6}
$$
在基 $([\sigma],[\omega_I],[\bar\sigma])$ 下齐次坐标为 $[1:-2\zeta:-\zeta^2]$；齐次延拓到 $\mathbb P^1$，即 $[s:t]\mapsto[s^2:-2st:-t^2]$，是二次 Veronese 嵌入后复合可逆射影线性变换。因此这是射影平面中的光滑二次曲线，其像在原三形式坐标中满足 $b\cdot b=0$，且全部曲线点由该参数化得到（也可由齐次方程 $y^2+4xz=0$ 对 $x\ne0$ 的点反解参数，并检查 $x=0$ 的唯一无穷远点）。它常称为超 Kähler 的 twistor 周期曲线。这里已给球面复结构族与全纯的二次周期参数化；若讨论整个 twistor 总空间的复结构和其全纯投影，还需要额外核对总空间的可积性，不由仅仅逐纤维可积性自动推出。

## 143.4　体积多项式与二次形式

对于实 $a\ne0$，$\omega_a=|a|\omega_{a/|a|}$，而 $L_{a/|a|}$ 是与同一实度量 $g$ 正交的复结构。其复定向与原复结构一致：球面连通、定向只能离散变化，且在 $a=(1,0,0)$ 与原定向相同。Kähler 体积公式于是给
$$
                             \omega_a^{\,2m}=(2m)!\,|a|^{2m}\,dV_g.
$$
这在 $a=0$ 也成立。两边均为 $a$ 中的齐次 $2m$ 次多项式，因在实三维空间处处相等，复化系数后仍恒等，故
$$
                 \int_X\omega_a^{\,2m}
                    =(2m)!\operatorname{Vol}_g(X)
                               (a_1^2+a_2^2+a_3^2)^m,\qquad a\in\mathbb C^3 .
\tag{143.7}
$$
特别地当 $m=1$（实四维）时，这个公式经极化直接得到
$$
            \int_X\omega_I^2=\int_X\omega_J^2=\int_X\omega_K^2=2\operatorname{Vol}_g(X),
       \qquad \int_X\omega_i\wedge\omega_j=0\ (i\ne j).
$$
因此在 $W$ 上，二次上同调交叉配对就是标准正定三维点积乘以 $2\operatorname{Vol}_g(X)$。式 (143.6) 的周期二次曲线正是其复化各向同性直线，而对其中任意非零向量 $b$，$b\cdot\bar b>0$，故 $\int_X\omega_b\wedge\overline{\omega_b}>0$。在高维 $m>1$，(143.7) 仍给 $W$ 上的顶次交积多项式；但不由这一计算直接推出一般 $H^2(X)$ 上的 Beauville–Bogomolov 二次型及完整 Fujiki 定理，这属于额外的整体几何。

## 习题

<div data-mb-exercise="ch143-ex01">

**练习 143.1。** 用四元数关系证明 (143.1)，并验证若 $a,b$ 为互相垂直的实单位向量，$L_a,L_b$ 两两反交换且其乘积为 $L_{a\times b}$。

</div>

<div data-mb-exercise="ch143-ex02">

**练习 143.2。** 对参数 $\zeta=1$ 和 $\zeta=i$，分别计算 $a(\zeta),b(\zeta)$ 以及 (143.4) 的全纯辛形式，直接核对 $b\times a=i b$。

</div>

<div data-mb-exercise="ch143-ex03">

**练习 143.3。** 在基 $([\sigma],[\omega_I],[\bar\sigma])$ 中写出 (143.6) 的齐次像方程，证明其像无奇点，并判断 $[0:0:1]$ 对应哪个复结构。

</div>

<div data-mb-exercise="ch143-ex04">

**练习 143.4。** 在实四维紧超 Kähler 流形上，用 (143.7) 计算 $\int_X(\omega_I+2\omega_J+3\omega_K)^2$ 及 $\int_X\Sigma_\zeta\wedge\Sigma_\zeta$。

</div>

<div data-mb-exercise="ch143-ex05">

**练习 143.5。** 在实八维紧超 Kähler 流形上，由 (143.7) 比较 $a_1^2a_2^2$ 的系数，求 $\int_X\omega_I^2\wedge\omega_J^2$ 与 $\operatorname{Vol}_g(X)$ 的关系。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十三章)
