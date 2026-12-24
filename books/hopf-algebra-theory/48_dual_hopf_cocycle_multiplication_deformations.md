# 第四十八章　有限对偶中的乘法余循环变形：扭转余乘的镜面公式

余乘扭转固定了群代数的乘法而改变余乘；对于有限维代数，逐一对偶会交换乘法和余乘的角色。因此必然存在一种与该扭转对偶的乘法变形：保持余代数不动，只改变代数的乘法。本章把以前的扭转元解释为有限对偶上取标量的二元函数，严格推导它的卷积余循环方程以及带两侧标量的变形乘积。然后在十六维例子上定义按两个陪集支撑的 Fourier 函数，直接计算乘积、余乘、反极，恢复上一章发现的矩阵块，而不必从无限维代数对偶或形式展开中猜测公式。

## 48.1 扭转元与标量卷积余循环

设 $H$ 为有限维 Hopf 代数，$B=H^*$ 为其有限对偶 Hopf 代数，配对记为 $\langle f,h\rangle=f(h)$。按照[群代数与函数代数的有限对偶](01_introduction_to_hopf_algebra_theory.md)，$H$ 的乘法对偶为 $B$ 的余乘，$H$ 的余乘对偶为 $B$ 的乘法。在 $B\otimes B$ 与 $H\otimes H$ 之间使用非退化的张量配对。

设 $J$ 是上一章约定的归一化扭转元，定义两个双线性标量泛函
$$
 \omega(f,g)=\langle f\otimes g,J\rangle,\qquad
 \overline\omega(f,g)=\langle f\otimes g,J^{-1}\rangle.
$$
以 Sweedler 记号 $\Delta_B(f)=\sum f_1\otimes f_2$。在双线性泛函之间定义卷积
$$
 (\omega*\theta)(f,g)=\sum\omega(f_1,g_1)\theta(f_2,g_2).
$$
由于 $B$ 的余乘来自 $H$ 的乘法，
$$
 (\omega*\overline\omega)(f,g)
  =\langle f\otimes g,JJ^{-1}\rangle
  =\varepsilon_B(f)\varepsilon_B(g),
$$
另一方向同理，所以 $\omega$ 卷积可逆，$\overline\omega$ 为逆元。扭转的归一化条件对偶成
$$
 \omega(1_B,f)=\varepsilon_B(f)=\omega(f,1_B).
$$
这里 $1_B$ 是原 $H$ 的余单位，而 $\varepsilon_B(f)=f(1_H)$。

将 $J$ 的扭转方程与 $f\otimes g\otimes h$ 配对，左侧将 $J\otimes1$ 与 $(\Delta_H\otimes\operatorname{id})J$ 分别配对，并使用余单位消去第三因子的一次分解，得到
$$
 \boxed{\displaystyle
 \sum\omega(f_1,g_1)\omega(f_2g_2,h)
  =\sum\omega(g_1,h_1)\omega(f,g_2h_2).}
$$
其中 $f_2g_2,g_2h_2$ 为 $B$ 中原来的乘积。这就是标量 Hopf 二余循环条件。在有限维时它与扭转方程严格等价：所有双线性泛函唯一对应 $H\otimes H$ 中的元素，卷积只是该张量代数乘法的配对形式；所有三重张量配对也非退化。所以反方向，给 $B$ 上任意满足卷积可逆、归一及上述余循环方程的 $\omega$，必给唯一的归一化扭转元 $J$。

## 48.2 新乘积的三重余乘公式

在 $B$ 上保持原余乘 $\Delta_B$ 与余单位 $\varepsilon_B$ 不变，定义新乘积
$$
 \boxed{\displaystyle
 f\star g=\sum\omega(f_1,g_1) f_2g_2\overline\omega(f_3,g_3).}
$$
这里三重下标表示迭代余乘 $\Delta_B^{(2)}(f)=\sum f_1\otimes f_2\otimes f_3$，它不依赖括号方式。为验证公式，取任意 $h\in H$，利用对偶配对可将右侧依次与三个因子 $J,\Delta_H(h),J^{-1}$ 配对，从而
$$
 \langle f\star g,h\rangle
 =\langle f\otimes g,J\Delta_H(h)J^{-1}\rangle
 =\langle f\otimes g,\Delta^J_H(h)\rangle.
$$
因此 $B$ 的新乘法恰是扭转余乘的对偶。因为 $(H,\Delta_H^J)$ 已经按扭转方程验证为双代数，取有限对偶后 $(B,\star,\Delta_B)$ 同样为双代数，结合律由余结合律严格给出。若相应扭转已具反极 $S^J_H$，则新反极就是它的转置
$$
 S_{B,\omega}(f)=f\circ S_H^J .
$$
这一结论可通过反极左右卷积恒等式与有限对偶配对直接核对。尤其当 $H=\mathbb CG$ 且 $J$ 来自有限交换子群字符余循环时，第四十五章已经显式证明反极存在，故得到的是真正的 Hopf 乘法变形。

注意这不是仅乘一个 $\omega(f_1,g_1)$ 的单边变形，而必须配上逆余循环 $\overline\omega(f_3,g_3)$。两侧来自共轭 $J\Delta_H(h)J^{-1}$，这个结构保证保留原余单位和余乘相容性。

## 48.3 十六阶半直积群的 Fourier 函数计算

沿用[第四十六章半直积](46_twisted_group_algebra_coalgebra_blocks_and_tensor_equivalence.md)，设 $A=\mathbb F_2^3$，$T$ 交换第二、第三坐标，$G=A\rtimes\mathbb Z/2$。元素记为 $(a,t)$，其中 $t=0,1$，乘法是
$$
 (a,t)(b,s)=(a+T^t b,t+s).
$$
定义 $B=\mathbb C^G$ 中的 Fourier 函数
$$
 f_{p,t}(a,s)=\delta_{t,s}(-1)^{p\cdot a},
 \qquad p\in\mathbb F_2^3,\ t\in\mathbb F_2.
$$
每个固定 $t$ 的八个函数构成该陪集上函数的基。若用群代数的配偶基 $e_q\tau^s$，其中 $\tau=(0,1)$，则
$\langle f_{p,t},e_q\tau^s\rangle=\delta_{p,q}\delta_{t,s}$，这是有限字符正交性。

原点乘、原余乘与余单位分别为
$$
 \begin{aligned}
 f_{p,t}f_{q,s}&=\delta_{t,s}f_{p+q,t},\\
 \Delta_B(f_{p,t})&=\sum_{v+w=t} f_{p,v}\otimes f_{T^v p,w},\\
 \varepsilon_B(f_{p,t})&=\delta_{t,0}.
 \end{aligned}
$$
第二式直接来自 $f_{p,t}((a,v)(b,w))=\delta_{t,v+w}(-1)^{p\cdot a+(T^vp)\cdot b}$。第一式只在同一陪集上的函数相乘才非零，单位为 $f_{0,0}+f_{0,1}$。设特征标余循环 $\sigma(p,q)=(-1)^{p_1q_2}$，将对应 $J$ 对偶成
$$
 \omega(f_{p,t},f_{q,s})
  =\delta_{t,0}\delta_{s,0}\sigma(p,q).
$$
逆余循环泛函也有同样的支撑，系数取 $\sigma(p,q)^{-1}$（本例为符号，等于自身）。由迭代余乘，
$$
 \Delta_B^{(2)}(f_{p,t})
 =\sum_{u+v+w=t}
 f_{p,u}\otimes f_{T^up,v}\otimes f_{T^{u+v}p,w}.
$$
代入三因子新乘积，最前和最后的标量泛函迫使两组下标的 $u,w$ 均为零，因此中间的陪集下标是 $t$ 与 $s$，只有 $t=s$ 后中间乘积才非零。若两者相等，最后权重分别为 $T^tp,T^tq$。所以得到明确乘法
$$
 f_{p,t}\star f_{q,s}
 =\delta_{t,s}\frac{\sigma(p,q)}{\sigma(T^t p,T^t q)}f_{p+q,t}
 =\delta_{t,s}(-1)^{t p_1(q_2+q_3)}f_{p+q,t}.
$$
当 $t=0$ 时，新乘法与旧点乘一致；当 $t=1$ 时，就出现第四十六章的八维扭曲群代数块 $\mathbb C^8$ 所没有的非交换性。这八维新代数为 $M_2(\mathbb C)\oplus M_2(\mathbb C)$，两个陪集分块总体构成
$$
 (B,\star)\cong\mathbb C^8\oplus M_2(\mathbb C)\oplus M_2(\mathbb C).
$$
而 $B$ 的余代数仍与原来完全相同。

最后核对反极。令 $u_p=\sigma(p,p)$，上一章反极公式给
$S^J_H(e_p\tau^t)=(u_{T^tp}/u_p)e_{T^tp}\tau^t$，因为原反极为 $S(e_p\tau^t)=e_{T^tp}\tau^t$，而以 $U$ 共轭分别给左右权系数。取对偶便得到
$$
 S_{B,\omega}(f_{p,t})=\frac{u_p}{u_{T^tp}}f_{T^tp,t}.
$$
该式与余乘及 $\star$ 一起完整给出了十六维 Hopf 代数的对偶模型，因此可以独立于群代数原模型计算。

## 习题

<div data-mb-exercise="ch48-ex01">

利用非退化张量配对证明卷积泛函乘积对应扭转元乘积。由 $\omega*\overline\omega=\varepsilon_B\otimes\varepsilon_B$ 反过来证明相应 $J$ 可逆。

</div>

<div data-mb-exercise="ch48-ex02">

从三重余乘公式直接证明新乘积的单位仍为 $1_B$，并验证 $\varepsilon_B(f\star g)=\varepsilon_B(f)\varepsilon_B(g)$。只使用归一化和卷积逆条件。

</div>

<div data-mb-exercise="ch48-ex03">

若 $B=kG$ 本身是普通群代数，任意归一化卷积可逆余循环泛函作用于群状元 $g,h$ 得 $\omega(g,h)\ne0$。说明此时新乘积与原乘积为何相同。

</div>

<div data-mb-exercise="ch48-ex04">

在十六维 Fourier 函数模型中取 $p=(1,0,0),q=(0,1,0)$，计算 $f_{p,1}\star f_{q,1}$ 与反序乘积，以及 $f_{p,0}\star f_{q,1}$，验证非交换性与陪集分块。

</div>

<div data-mb-exercise="ch48-ex05">

在具体对偶模型中，逐项使用 $\Delta_B$、$\star$、$S_{B,\omega}$ 核对
$\sum S_{B,\omega}((f_{p,t})_1)\star(f_{p,t})_2=\varepsilon_B(f_{p,t})(f_{0,0}+f_{0,1})$；
明确区分 $t=0$ 和 $t=1$ 两个情形。

</div>
