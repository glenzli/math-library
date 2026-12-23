# 第二十二章　从周期格得到 Liouville–Arnold 作用角坐标

几个彼此 Poisson 对易的积分不只是给一条轨道贴上几个常数。固定这些常数后，每个积分还生成一个沿同一纤维运动的流。如果纤维紧且连通，这群流能把纤维上的任意两点接起来，而且返回原点的时间组合构成整格。但邻近纤维的整格通常随位置改变，原来那几个积分未必已经给出周期一的运动。本章先追踪周期格怎样随纤维变化，再证明由周期读出的几份一形式自动闭合，因而能积分成作用坐标；最后补上令辛形式真正标准的角坐标。

## 22.1　为什么一条紧正则纤维是环面

沿用[第二章](02_hamiltonian_flows_symplectic.md)的约定 $\iota_{X_f}\omega=df$，并写 $\{f,g\}=df(X_g)$。设 $(M,\omega)$ 是 $2n$ 维辛流形，$F=(F_1,\ldots,F_n):M\to B\subset\mathbb R^n$ 是到开集的满射下沉。假设 $\{F_i,F_j\}=0$ 对所有 $i,j$ 成立，且每条纤维 $L_b=F^{-1}(b)$ 紧且连通。符号 $b_j$ 是底空间坐标，不是纤维方向上的角。

**命题 22.1（平移与周期格）。** 在每条 $L_b$ 上，$X_{F_1},\ldots,X_{F_n}$ 生成传递的 $\mathbb R^n$ 作用，公共稳定子 $\Lambda_b$ 是满秩整格。于是 $L_b$ 是 Lagrange 环面。

**证明。** $\{F_i,F_j\}=0$ 说明 $X_{F_j}$ 保持每个 $F_i$，所以这些场沿纤维；由下沉条件与 $\omega$ 非退化，它们线性无关。纤维维数为 $n$，因此恰张成其切空间。其互相辛配对为零，故纤维 Lagrange。[第十章的 Poisson 交换式](10_equivariant_moment_maps_and_poisson_brackets.md)说明这些场两两对易。每条纤维紧，故各场在纤维上的流沿整个实时间存在；合成这些流，得到 $\mathbb R^n$ 的光滑作用，记为 $\Phi^v$（$v\in\mathbb R^n$）。轨道映射在零的导数满秩，因而每条轨道开；纤维连通，只可能有一个轨道。作用群交换，所以同一纤维上的稳定子不随所选点而改变。

稳定子闭且离散，离散性由轨道映射在零附近局部可逆；轨道映射诱导微分同胚 $\mathbb R^n/\Lambda_b\to L_b$。后者紧，故 $\Lambda_b$ 必张成整个实空间，否则商还能满射到一个非零实线性空间，与紧性矛盾。取其中 $n$ 个实线性无关向量生成子格，其基本平行体闭包紧；每个 $\Lambda_b$ 的陪集可在其中选代表，闭离散性说明代表只能有有限多个。因此 $\Lambda_b$ 是有限生成无挠群且秩为 $n$，即满秩整格。$\square$

所谓「周期」是所有分时间参数一起作用以后返回，不是说原先每个单独的 $X_{F_j}$ 都有闭轨。对固定的环面，沿某个不与周期格方向有理对齐的直线，完全可能永不回到初点。

## 22.2　周期格如何随底点移动

**引理 22.2（局部周期基）。** 对任意 $b_0$，可在其小邻域取光滑映射 $v^{(1)}(b),\ldots,v^{(n)}(b)\in\mathbb R^n$，使它们在每个 $b$ 给出 $\Lambda_b$ 的一组整数基。

**证明。** 由下沉在 $b_0$ 附近取一个光滑局部截面 $\sigma(b)\in L_b$。给定 $v_0\in\Lambda_{b_0}$，考虑 $\Phi^v(\sigma(b))=\sigma(b)$。在截面附近的下沉坐标中，两个点的底坐标都已是 $b$，只需等同 $n$ 个垂直坐标；对 $v$ 的导数因竖直场张成而可逆。于是隐函数定理将 $v_0$ 唯一地延拓成附近的周期。对 $b_0$ 处的一组周期基分别延拓；缩小邻域后，这些延拓保持实线性无关。

还须排除邻近纤维出现没有被这些向量生成的周期。否则有 $b_k\to b_0$ 和额外周期 $w_k$。按上述延拓基减去整数组合，可使 $w_k$ 的各个基坐标都在 $[-1/2,1/2]$ 中，同时 $w_k\ne0$。取子列有极限 $w$，连续性保证 $\Phi^w(\sigma(b_0))=\sigma(b_0)$。它在 $b_0$ 的周期基中的坐标仍在该立方体内，因必须为整数，所以 $w=0$。但对周期零应用同一个隐函数定理，在 $(b_0,0)$ 附近每个 $b$ 的唯一小周期就是恒零，故 $w_k\ne0$ 不可能成立。$\square$

**定理 22.3（紧正则族的作用角坐标）。** 缩小 $b_0$ 周围的开集后，可在整个纤维邻域取作用坐标 $I_1,\ldots,I_n$ 和圆值角坐标 $\theta_1,\ldots,\theta_n\in\mathbb R/\mathbb Z$，使
$$
\omega=\sum_{i=1}^n d\theta_i\wedge dI_i,\qquad
X_{I_i}=\partial_{\theta_i}.
$$
作用坐标来自底空间，角坐标沿环面；角的微分是圆上的全局一形式，不需要选全局实值角。

**证明。** 取引理 22.2 的周期基，写底空间上的一形式
$$
\alpha_i=\sum_{j=1}^n v_j^{(i)}(b)\,db_j,
\qquad
Z_i=\sum_{j=1}^n v_j^{(i)}(F)\,X_{F_j}.
$$
则 $\iota_{Z_i}\omega=F^*\alpha_i$。因为 $Z_i$ 沿纤维且系数在纤维上不动，其时间 $\tau$ 的流 $\varphi_i^\tau$ 是 $\Phi^{\tau v^{(i)}(b)}$，时间一为恒等。Cartan 公式给 $\mathcal L_{Z_i}\omega=F^*d\alpha_i$，而该流保持 $F$，故
$$
(\varphi_i^1)^*\omega-\omega=\int_0^1(\varphi_i^\tau)^*F^*d\alpha_i\,d\tau
=F^*d\alpha_i.
$$
左边为零，且下沉的拉回在微分形式上单射，所以 $d\alpha_i=0$。在小球上写 $\alpha_i=dI_i$；因这些一形式张成，$I_i$ 是局部底坐标，且 $Z_i=X_{I_i}$（在 $M$ 上把 $I_i$ 与其拉回同记）。

以截面为每条环面的原点，通过 $\Phi^{\sum_i\theta_i v^{(i)}(b)}(\sigma(b))$ 给出底开集与 $\mathbb T^n$ 乘积的参数化。它逐纤维双射；垂直导数可逆且底上为恒等，所以是微分同胚。在这份参数化下 $\iota_{\partial_{\theta_i}}\omega=dI_i$，且辛形式对所有角平移不变。故 $\omega-\sum_i d\theta_i\wedge dI_i$ 没有竖直分量，且系数不依赖角，因而来自底空间的一份闭二形式 $\beta$。再次缩小坐标域，取 $\beta=d(\sum_i g_i(I)\,dI_i)$；把旧角 $\theta_i$ 换成 $\theta_i+g_i(I)$，其微分产生的额外项恰是 $\beta$，所以在新角下辛形式为所需标准形。$\square$

**例 22.4（作用的单位取决于角周期）。** 在 $(q,p)$ 平面上取 $E=(q^2+p^2)/2$。按本书正号，$X_E=p\partial_q-q\partial_p$ 顺时针转动，每圈需 $2\pi$。若角的周期规范为一，周期格的正生成元是 $2\pi$，故取 $I=2\pi E$ 而不是 $E$。用顺时针角 $\varphi$ 写 $q=\sqrt{2E}\cos\varphi,\ p=-\sqrt{2E}\sin\varphi$，即有 $dq\wedge dp=d\varphi\wedge dE=d(\varphi/2\pi)\wedge dI$。局部定理的背景见 [Cannas da Silva, *Lectures on Symplectic Geometry*](https://link.springer.com/book/10.1007/978-3-540-45330-7)。

## 习题

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 对 $\mathbb T^n\times\mathbb R^n$ 上的 $\omega=\sum_jd\theta_j\wedge dp_j$，取 $F_j=p_j$。求竖直流、周期格和相应作用坐标，并检查时间 $1/2$ 的某个坐标流是否已返回。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 在 $\mathbb T^2\times\mathbb R^2$、$\omega=\sum_jd\theta_j\wedge dJ_j$ 上，改用积分 $F_1=J_1$、$F_2=J_1+2J_2$。求两场合成的周期格整数基，以此重新得到 $J_1,J_2$ 的微分。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 对两个去掉原点的振子相平面，设 $E_j=(q_j^2+p_j^2)/2$，取 $F_j=\nu_j E_j$，其中 $\nu_j>0$ 为给定常数。求 $\mathbb R^2$ 作用的周期格、作用坐标和 $F_1+F_2$ 的两条角速度。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 若已取局部坐标使 $\omega=d\theta_1\wedge dI_1+d\theta_2\wedge dI_2+c\,dI_1\wedge dI_2$，其中 $c$ 常数，找出只改动第一个角的坐标修正。验证新旧的两个 $X_{I_j}$ 相同。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 在 $(\mathbb R/\mathbb Z)\times(\mathbb R\setminus\{0\})$ 上取 $\omega=d\theta\wedge dp$、$F=p^2$。说明纤维紧而不连通，求正、负 $p$ 两分支的角速度，并解释为什么命题 22.1 的传递性必须逐连通分支表述。

</div>

[查看本章习题解答](SOLUTIONS.md#第二十二章)
