# 第一百三十章　平坦线丛与 Picard 复环面

复环面的整数 $(1,1)$ 类决定一个全纯线丛可以有什么第一陈类，但第一陈类并不能区分全部全纯线丛：例如，同一个拓扑平凡的光滑线丛可以有不同的全纯结构。本章把没有曲率的那部分线丛精确描述为格上的酉字符，再把这一描述与 Dolbeault 上同调联系起来，得到 Picard 复环面。

## 130.1　零陈类与平坦酉度量

设 $T=V/\Lambda$ 为复维 $g$ 的紧复环面，$L$ 为其全纯线丛，赋以任意光滑 Hermitian 度量 $h$。由 Chern–Weil 公式，$iF_h/(2\pi)$ 是代表整数第一陈类的实闭 $(1,1)$ 形式。若此陈类为零，则 $iF_h$ 为实 de Rham 正合形式。因为 $T$ 是紧 Kähler 流形，使用第六十八章的 $dd^c$ 引理，存在光滑实函数 $\phi$ 使
$$
                                iF_h=i\partial\bar\partial\phi.
$$
若首先由引理得到复值势，可取其实部：对实 $(1,1)$ 形式，算子 $i\partial\bar\partial$ 与实结构相容。改度量为 $h'=e^\phi h$，则由 Chern 曲率的局部公式
$$
                         F_{h'}=F_h-\partial\bar\partial\phi=0 .
$$
所以每一个零第一陈类的全纯线丛都具有平坦的 Chern 联络。反向显然给实第一陈类为零；环面的整数二次上同调自由无挠（见第 126.3 节），故整数第一陈类也为零。

若同一全纯线丛有两个平坦度量 $h_1,h_2$，写 $h_2=e^u h_1$，则实光滑函数 $u$ 满足 $\partial\bar\partial u=0$。在平坦 Kähler 度量上取迹，得 $u$ 调和；紧连通性使 $u$ 为常数。于是平坦度量只相差正常数，给出相同 Chern 联络。

## 130.2　酉字符的构造与唯一性

给任意群同态 $\rho:\Lambda\to U(1)$，用平移作用
$$
                        (z,u)\mapsto(z+\lambda,\rho(\lambda)u)
\tag{130.1}
$$
构造商线丛 $L_\rho$。因 $\rho$ 为常数全纯因子，商为全纯线丛；标准纤维度量 $|u|^2$ 和平凡联络在作用下均不变，故得到平坦度量。

反过来，对有平坦度量的全纯线丛，拉回到单连通覆盖空间 $V$。平坦联络在单连通空间上有全局平行框架：从固定点的单位向量沿路径平行传输，零曲率保证其对同端点的路径同伦不变（在线丛局部相当于闭的联络一形式积分对同伦不变），而单连通保证无路径依赖。该单位框架的 $(0,1)$ 协变导数为零，故是全纯框架。覆盖的每个格平移保持拉回的联络与度量，因此在这个平行框架中作用为一个常数酉因子。复合平移给这些常数的群乘法律，所以得到 (130.1) 中的字符表示。这里 $\rho$ 采用格作用因子的约定，若按闭路的平行传输定义 holonomy，可能得到它的逆；分类使用前者，不影响结论。

证明不同的酉字符不会给同构全纯线丛。若 $L_\rho\simeq L_\sigma$，两者的比丛 $L_{\sigma\rho^{-1}}$ 有处处非零的全纯截面。覆盖空间中该截面由整函数 $f$ 表示，满足
$$
                    f(z+\lambda)=\sigma(\lambda)\rho(\lambda)^{-1}f(z).
$$
因此 $|f|$ 周期，在全空间有界。多复变量 Liouville 定理（沿坐标线迭代一元结论）给 $f$ 为常数，且非零，故 $\sigma=\rho$。同样的证明还表明，若 $\rho$ 不是平凡字符，则 $H^0(T,L_\rho)=0$：任意非零全纯截面对应有界整函数，必为非零常数，从而字符平凡，矛盾。张量积与字符逐点相乘对应。

综上，零陈类的全纯线丛同构类组成的群 $\operatorname{Pic}^0(T)$ 可与 $\operatorname{Hom}(\Lambda,U(1))$ 明确识别。由于 $\Lambda$ 自由秩 $2g$，后者作为实 Lie 群自然是 $2g$ 维实环面。下一节进一步解释其复结构。

## 130.3　指数正合列及复结构

在 $T$ 的全纯函数层 $\mathcal O_T$ 上有指数正合列
$$
            0\longrightarrow\mathbb Z\longrightarrow\mathcal O_T
                    \xrightarrow{\exp(2\pi i\,\cdot)}
                   \mathcal O_T^*\longrightarrow1 .
$$
局部无零全纯函数具有全纯对数，所以右侧在层的意义下满射；指数核恰为局部常整数。全纯线丛按过渡函数表示为 $H^1(T,\mathcal O_T^*)$，连接映射至 $H^2(T,\mathbb Z)$ 是第一陈类（第 47 章的整数对数障碍）。取上同调正合列可读出
$$
            \operatorname{Pic}^0(T)
             \simeq H^1(T,\mathcal O_T)/\operatorname{im}(H^1(T,\mathbb Z)).
\tag{130.2}
$$
Dolbeault 同构及第 126.2 节的平坦调和计算给 $H^1(T,\mathcal O_T)\simeq V^{0,1*}$。将整数上同调看作常系数实一形式中周期为整数的格。自然层映射 $\mathbb Z\to\mathcal O_T$ 在 de Rham 和 Dolbeault 分解下对应取实闭形式的 $(0,1)$ 部分：若在局部写闭形式 $\alpha=du_i$，则局部原函数的差为常数 Čech 余循环，而 $\bar\partial u_i=\alpha^{0,1}$ 拼成全局 Dolbeault 形式；Čech 号差规范若相反，只改变整个格的符号，quotient 不变。

取 $(0,1)$ 部分的映射 $\alpha\mapsto\alpha^{0,1}$ 从常系数实一形式到 $V^{0,1*}$ 是实线性同构：实形式满足 $\alpha^{1,0}=\overline{\alpha^{0,1}}$，因此若 $(0,1)$ 部分为零，则原形式为零；任意 $\beta\in V^{0,1*}$ 则来自实形式 $\beta+\bar\beta$。周期整格在此同构下仍为满格。于是 (130.2) 将 $\operatorname{Pic}^0(T)$ 表示为复维 $g$ 的复环面，而不仅是一个集合或实拓扑群。它通常称为原复环面的对偶复环面。

## 130.4　给定第一陈类的全部线丛

令 $\operatorname{NS}(T)$ 表示 $H^2(T,\mathbb Z)$ 中具有 $(1,1)$ 型实代表的子群。任何全纯线丛的第一陈类均属于这一子群，因为其 Chern 曲率具有 $(1,1)$ 型。反过来，对任意这类整类，其平坦调和代表是第 126.2 节的常系数 $(1,1)$ 形式，给出整、$J$ 不变实交错形式 $E$，不必正定。第 127.1–127.3 节的格因子构造对一般这样的 $E$ 仍成立：$H$ 可能不正定，但 $e^{-\pi H(z,z)}$ 处处为严格正的纤维度量，群作用律及曲率计算不依赖正定性。于是具有此陈类的全纯线丛 $L_E$ 确实存在。

若 $L$ 是任何具有相同陈类的线丛，则 $L\otimes L_E^{-1}$ 的陈类为零，因此唯一同构于某个 $L_\rho$。也就是说
$$
                       L\simeq L_E\otimes L_\rho,\qquad
                           \rho\in\operatorname{Hom}(\Lambda,U(1)).
\tag{130.3}
$$
固定一个格基后，选择第 127.2 节那个由 $E$ 确定的 $\chi_E$，其格因子就可写为
$$
         \chi_E(\lambda)\rho(\lambda)
             \exp(\pi H(z,\lambda)+\tfrac\pi2 H(\lambda,\lambda)).
$$
这里第一陈类 $E$ 及酉字符 $\rho$ 唯一确定同构类；换一种 $\chi_E$ 规范可能改变同一个线丛对应的 $\rho$，但不会改变陈类及线丛本身。这个论证给出了复环面线丛的 Appell–Humbert 分类的一种规范化表述。相应地，存在群的正合列
$$
                 0\longrightarrow\operatorname{Pic}^0(T)
                      \longrightarrow\operatorname{Pic}(T)
                      \xrightarrow{c_1}\operatorname{NS}(T)
                      \longrightarrow0.
$$
这里不把任意整数二次类都误认为可以由全纯线丛实现；型别条件至关重要。

## 习题

<div data-mb-exercise="ch130-ex01">

**练习 130.1。** 设 $\rho$ 为格上的酉字符，构造 $L_{\rho^{-1}}$ 与 $L_\rho$ 的张量积平凡化，并证明 $L_\rho$ 为全纯平凡线丛的充要条件是 $\rho=1$。

</div>

<div data-mb-exercise="ch130-ex02">

**练习 130.2。** 对 $T=\mathbb C/(\mathbb Z+i\mathbb Z)$，令 $\rho(1)=e^{2\pi i a}$、$\rho(i)=e^{2\pi i b}$，$a,b\in\mathbb R$。判断何时 $L_\rho$ 有非零全纯截面，并给出 $L_\rho^{\otimes m}$ 为平凡的充要条件。

</div>

<div data-mb-exercise="ch130-ex03">

**练习 130.3。** 在同一平方椭圆环面上，将实坐标形式 $dx,dy$ 投影为 $(0,1)$ 部分，计算 (130.2) 中对偶复环面的周期格。

</div>

<div data-mb-exercise="ch130-ex04">

**练习 130.4。** 设 $L_1,L_2$ 是同一复环面上全纯线丛，且 $c_1(L_1)=c_1(L_2)$。证明二者的比丛具有平坦度量，并说明如何判断它们是否全纯同构。

</div>

<div data-mb-exercise="ch130-ex05">

**练习 130.5。** 若 $T$ 复维 $g$，$L$ 具有严格正陈曲率，$\rho$ 为任意酉字符，证明 $L\otimes L_\rho$ 仍具有正曲率；利用已有定理给出其高次上同调消失和高幂射影嵌入的结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十章)
