# 第三十六章　从 Milnor 管到球面开书：局部纤维与消失球

把结点 $uv=0$ 的右侧改成很小的非零数，闭球内的解组成一个圆环。沿着右侧数值绕零一周，可以让圆环的一端保持 $u$ 的相位，另一端保持 $v$ 的相位。绕完以后两端都回到原处，中间横跨圆环的弧却多绕了一圈。要判断这种现象是否属于原点的奇性，首先得保证球边界和纤维横截，并找出参数变化时边界的识别。这个过程也解释了[第二十八章](28_resolution_blocks_and_milnor_monodromy_zeta.md)中使用的紧纤维和球面链环补集如何给出同一个回归。

## 36.1 先在零纤维上选球

设 $n\ge1$，$f:(\mathbb C^{n+1},0)\to(\mathbb C,0)$ 是全纯函数芽，且原点是孤立临界点。取开邻域 $U$ 上的代表，缩小到 $df_z$ 只在 $z=0$ 时为零。令 $\rho(z)=\sum_{j=0}^n|z_j|^2$，记 $B_\epsilon=\{\rho\le\epsilon^2\}$、$S_\epsilon=\partial B_\epsilon$，并取 $B_\epsilon\subset U$。定义
$$
F_{\epsilon,t}=f^{-1}(t)\cap B_\epsilon,\qquad
K_\epsilon=f^{-1}(0)\cap S_\epsilon.
\tag{36.1}
$$
前者是取非零值时的候选紧纤维，后者是零纤维的链环。这两者的比较要先在球面上控制 $f$ 的微分。

**外部输入定理（实解析选弧）。** 设 $A$ 在实解析流形中局部由有限个解析等式和严格不等式的布尔组合定义。若 $p\in\overline A\setminus A$，则存在在 $s=0$ 处实解析的弧 $\gamma$，满足 $\gamma(0)=p$，且对所有充分小的 $s>0$ 有 $\gamma(s)\in A$。见 [Łojasiewicz, Sur la géométrie semi- et sous-analytique, 1993, §II.3, pp. 1581–1582](https://aif.centre-mersenne.org/article/AIF_1993__43_5_1575_0.pdf#page=8) 的半解析选弧和弧参数化。以下用它把趋近原点的坏点变成一条可求导的弧。

**命题 36.1（球面横截）。** 存在 $\epsilon_*>0$，使得每个 $0<\epsilon\le\epsilon_*$ 都满足以下条件：零纤维在 $S_\epsilon$ 处横截，并且存在 $\delta_\epsilon>0$，使 $f|_{S_\epsilon}$ 在 $S_\epsilon\cap\{|f|\le\delta_\epsilon\}$ 上是到 $\mathbb C$ 的实下沉。于是每个 $0<|t|\le\delta_\epsilon$ 的 $F_{\epsilon,t}$ 是紧的光滑实 $2n$ 维流形，带有来自内部复结构的定向，边界是 $f^{-1}(t)\cap S_\epsilon$。

**证明。** 在零纤维去掉原点的部分，$(\operatorname{Re}f,\operatorname{Im}f)$ 的实微分满秩。设 $A$ 是该部分上 $d\rho$ 消去 $\ker df$ 的点集。它由 $f=0$、$\rho>0$ 及 $(\operatorname{Re}f,\operatorname{Im}f,\rho)$ 的实 Jacobian 的全部三阶子式为零定义。若 $A$ 逼近原点，选一条上述弧。对 $s>0$，$\gamma'(s)\in\ker df_{\gamma(s)}$，所以 $(\rho\circ\gamma)'(s)=0$。这使正函数 $\rho(\gamma(s))$ 成为常数，却又因 $\gamma(0)=0$ 趋于零，矛盾。因而所有充分小的球面均横截于零纤维。

对固定的这种球面，在 $df_z$ 满秩时，$df_z|_{\ker d\rho_z}$ 满射等价于 $d\rho_z|_{\ker df_z}$ 非零。若后者非零，可以为任一目标向量先选 $df_z$ 的原像，再加上一个 $\ker df_z$ 中的向量使 $d\rho_z$ 为零。若后者为零，$\ker df_z\subseteq\ker d\rho_z$，限制映射的实秩便只有一。于是球面上 $f$ 的临界集闭且与 $K_\epsilon$ 不交。它若非空，紧性给出其上 $|f|$ 的一个正下界，选 $\delta_\epsilon$ 严格低于这个下界。若为空，球面限制已处处满秩。非零纤维在球内光滑，又横截球面，所以其交闭球有上述边界。必要时再缩小 $\delta_\epsilon$ 以保证所有这些值都出现：取一条使 $f$ 限制非恒定的过原点复直线，应用一元开映射定理。证毕。

同一个紧性论证适用于由两个正的小半径截出的闭环带。零纤维在环带中处处满足 $d\rho|_{\ker df}\ne0$。秩下降点集 $\{\operatorname{rank}d(\operatorname{Re}f,\operatorname{Im}f,\rho)<3\}$ 在环带中闭，故缩小目标圆盘后，整个环带内的对应小纤维上仍有 $d\rho|_{\ker df}\ne0$。这里两个半径固定之后才选共同的目标半径。

## 36.2 让小值移动，同时保住纤维的边界

记 $D_\delta=\{w\in\mathbb C:|w|<\delta\}$、$D_\delta^*=D_\delta\setminus\{0\}$。以下固定 $0<\epsilon\le\epsilon_*$ 和 $0<\delta\le\delta_\epsilon$。用**边界保持的局部平凡化**指一个覆盖基底开集的微分同胚，它把总空间的边界送到纤维的边界与该开集的乘积。

**命题 36.2（带边界 Milnor 管）。** 限制映射
$$
f:B_\epsilon\cap f^{-1}(D_\delta^*)\longrightarrow D_\delta^*
\tag{36.2}
$$
具有边界保持的光滑局部平凡化，纤维为 $F_{\epsilon,t}$。球面上的限制 $f:S_\epsilon\cap f^{-1}(D_\delta)\to D_\delta$ 可在整个圆盘上平凡化为 $K_\epsilon\times D_\delta$。特别地，$\partial F_{\epsilon,t}$ 与 $K_\epsilon$ 微分同胚。对任何两个足够小的正球半径，再取共同足够小的目标圆盘后，紧纤维及其圆周回归可通过带边界的纤维丛同构比较。

**证明。** 对任一紧子集 $C\subset D_\delta^*$，其逆像在闭球中紧。命题 36.1 给出内部和边界两处的下沉条件。将目标的两个实坐标向量场分别提升为向量场。边界上可在 $TS_\epsilon$ 内选线性右逆，例如取 $\ker d(f|_{S_\epsilon})$ 的正交补。在一条球面内侧的领圈上，$df$ 限制于球半径不变方向仍满秩，可用同样做法。球内其余区域用 $df$ 的右逆，再以单位分解拼接各提升。因每个提升有同样的目标值，拼接后仍是提升，且在边界切于边界。

在圆盘中的一个小凸邻域，沿从中心到 $t$ 的线段分别积分这组提升的线性组合。线段及邻域的紧闭包可以避开零，逆像紧保证积分存在到端点，边界切向性保证流保持内点与边界。反向走线段给出逆映射。参数对流的光滑依赖给出所需平凡化。这是带边界的 Ehresmann 论证。同样在球面上有到整个 $D_\delta$ 的真下沉，可直接从 $0$ 径向提升线段，得到第二个平凡化。

对两个半径 $\epsilon_1<\epsilon_2$，取稍小于 $\epsilon_1$ 的正半径，与 $\epsilon_2$ 共同确定上一节的闭环带，并选共同足够小的 $|t|$。在环带内 $\ker df$ 中选向量场 $W$ 满足 $d\rho(W)=1$，例如将 $\rho$ 的欧氏梯度正交投影到 $\ker df$，再除以投影长度的平方。$W$ 的流固定 $f$ 并以 $\rho$ 为时间，给同一小纤维两层球面间的乘积领圈。这组领圈随 $t$ 光滑变化。重新参数化领圈的半径区间，保持内端附近恒等，并把外端从 $\epsilon_1^2$ 移到 $\epsilon_2^2$，再与内侧的恒等映射拼接，给出在共同小参数域上的丛同构。证毕。

取 $0<\eta<\delta$，把 (36.2) 限制到圆周 $|t|=\eta$，以 $f/\eta$ 作到 $S^1$ 的投影，得到紧 Milnor 管。沿 $t=\eta e^{i\theta}$ 从 $\theta=0$ 到 $2\pi$ 提升，得到回归 $h:F_{\epsilon,\eta}\to F_{\epsilon,\eta}$。若在球面采用上一命题的圆盘平凡化，可规定提升在边界保持 $K_\epsilon$ 坐标，故 $h$ 固定边界。两种满足同一边界约定的提升逐时比较，得到纤维自身的一条微分同胚族，始于恒等且始终固定边界。因此它们给同一个固定边界的同痕类，并诱导相同的整数同调作用。

## 36.3 沿保持相位的流走到球面

球面补集上的候选投影为
$$
\phi:S_\epsilon\setminus K_\epsilon\longrightarrow S^1,\qquad
\phi(z)=f(z)/|f(z)|.
\tag{36.3}
$$
从紧管到球面的流须同时增大 $\rho$ 与 $|f|$，并保持 $f$ 的辐角。直接用径向伸缩时，一般全纯函数的各项会以不同速率变化。下面用选弧找到一个有这三个性质的向量场。

**命题 36.3（保持相位的外移场）。** 缩小代表的开邻域 $U$ 与 $\epsilon_*$ 后，在 $U\setminus f^{-1}(0)$ 上可取光滑实向量场 $V$，满足
$$
df_z(V_z)/f(z)=1,\qquad d\rho_z(V_z)>0.
\tag{36.4}
$$

**证明。** 记 $\langle a,b\rangle=\sum_j a_j\overline{b_j}$，$g=\overline{(\partial f/\partial z_j)_j/f}$，所以 $df_z(v)/f(z)=\langle v,g(z)\rangle$，而 $d\rho_z(v)=2\operatorname{Re}\langle v,z\rangle$。若 $z,g(z)$ 在 $\mathbb C$ 上线性无关，可以令 $\langle v,g(z)\rangle=\langle v,z\rangle=1$。若 $g(z)=\lambda z$，则只需 $\operatorname{Re}\lambda>0$，此时可取 $v=z/(\overline\lambda\rho(z))$。

在后一种情形，反设任意靠近原点均有 $\operatorname{Re}\lambda\le0$ 的点。乘以 $|f|^2$ 后，$g$ 可用实解析向量 $a=f\overline{(\partial f/\partial z_j)_j}$ 表示。线性相关性由 $a,z$ 的二阶子式为零给出，而 $\operatorname{Re}\lambda\le0$ 等价于 $\operatorname{Re}\langle a,z\rangle\le0$。带上 $|f|>0$ 的条件后，坏点集仍是半解析的。沿选取的坏点弧 $\gamma(s)=b s^m+O(s^{m+1})$，其中 $b\ne0$、$m\ge1$，写 $f(\gamma(s))=c s^k+O(s^{k+1})$，其中 $c\ne0$、$k\ge1$。于是
$$
\frac{(f\circ\gamma)'(s)}{f(\gamma(s))}
=\frac{k}{s}+O(1),\qquad
\langle\gamma'(s),\gamma(s)\rangle
=m\|b\|^2s^{2m-1}\bigl(1+O(s)\bigr).
$$
两式的商按链式法则等于 $\overline\lambda$，从而 $\overline\lambda=\bigl(k/(m\|b\|^2)\bigr)s^{-2m}(1+O(s))$。它在充分小的 $s>0$ 有正实部，与选弧条件矛盾。

给定一个满足 (36.4) 的点态解 $v_0$，可在其邻域用
$$
v(z)=v_0+\bigl(1-\langle v_0,g(z)\rangle\bigr)
             \frac{g(z)}{\langle g(z),g(z)\rangle}
$$
维持第一式。第二式是开条件，缩小邻域后保持。此处 $g$ 始终非零，因为 $df$ 只在原点为零。用光滑单位分解拼接局部解，第一式因仿射性保持，第二式因凸性保持。证毕。这是 Milnor 由复对数梯度构造外移流的方法。多项式原型见 [Milnor, Singular Points of Complex Hypersurfaces, 1968, Lemmas 4.3 与 5.9–5.10](https://www.jstor.org/stable/j.ctt1bd6kvv)。

**定理 36.4（紧管、紧页与开页）。** 在上述小半径范围内，对 $0<\eta<\delta$，外移流给出覆盖 $S^1$ 恒等的带边界丛同构
$$
B_\epsilon\cap\{|f|=\eta\}\ \xrightarrow{\ \sim\ }\
S_\epsilon\cap\{|f|\ge\eta\},
\tag{36.5}
$$
两侧投影均为 $f/|f|$。右侧的每个紧页与对应的 $F_{\epsilon,t}$ 微分同胚，$t=\eta e^{i\theta}$。在球面补集上，$\phi$ 是光滑纤维丛，页 $\phi^{-1}(e^{i\theta})$ 与 $F_{\epsilon,t}$ 的内部微分同胚。球面在 $K_\epsilon$ 附近有法向圆盘坐标，$\phi$ 是该圆盘的相位，因此构成以 $K_\epsilon$ 为装订的开书。开页在球面内的闭包由开页和 $K_\epsilon$ 组成，是与紧纤维微分同胚的带边界页。

**证明。** 在 $B_\epsilon\cap\{|f|\ge\eta\}$ 上，$d\rho(V)$ 有正下界。沿 $V$ 积分时，$f(z(s))=e^s f(z(0))$，所以辐角保持，出发自 $|f|=\eta$ 的轨道在有限时间到达 $S_\epsilon$，且交点唯一。反向从任一 $S_\epsilon\cap\{|f|\ge\eta\}$ 的点出发，轨道减小 $\rho$，在达到 $|f|=\eta$ 前全在同一个紧集内，所需时间为 $\log(|f|/\eta)$。在边角 $|f|=\eta$、$\rho=\epsilon^2$ 处所需时间为零。由于 $d\rho(V)>0$，首次到达球面的时间由隐函数定理光滑依赖起点。反向的时间公式也光滑，故得到带边界微分同胚。以边界点为起点时外移为恒等，因此 (36.5) 在源的球面边界同它在目标的截断边界之间给同一识别。

命题 36.2 在球面给出的 $K_\epsilon\times D_\delta$ 平凡化中，$f$ 读出圆盘坐标 $w$。在这一领圈内，固定辐角的页由 $(p,r)$ 参数化，$p\in K_\epsilon$、$r=|w|$。紧截断页的领圈有 $\eta\le r<\delta$，开页把这一段延长到 $0<r<\delta$。取从 $(\eta,\delta)$ 到 $(0,\delta)$ 的光滑递增重参数，在靠近 $\delta$ 处为恒等，给出开页与紧页内部的微分同胚。重参数对所有辐角相同，故还能比较整束的回归。对 $[\eta,\delta)$ 到 $[0,\delta)$ 改用光滑递增的带边界重参数，则在球面内补上 $r=0$，得到紧页的另一份代表，边界正是 $K_\epsilon$。证毕。

## 36.4 中间维数与最小的消失球

**外部输入定理（孤立超曲面奇点的 Milnor 数）。** 对本章的孤立全纯临界点，令 $\mathcal O_{n+1,0}=\mathbb C\{z_0,\ldots,z_n\}$ 为收敛幂级数局部环。商
$$
\mu(f)=\dim_{\mathbb C}
\mathcal O_{n+1,0}/(\partial f/\partial z_0,\ldots,\partial f/\partial z_n)
\tag{36.6}
$$
是有限的数。Milnor 纤维有 $\mu(f)$ 个 $n$ 维球的楔和的同伦型。原型见 [Milnor, 1968, Theorems 6.5 与 7.2](https://www.jstor.org/stable/j.ctt1bd6kvv)。全纯函数芽的陈述与收敛 Jacobian 商公式见 [Siersma–Tibăr, Vanishing Cycles of Polynomials, §§1.4–1.5](https://webspace.science.uu.nl/~siers101/Kiev_lecturesFINAL.pdf#page=2)。这里用楔和定理及球数的代数识别作为输入。因为紧纤维自身的边界有领圈，它和内部同伦等价，故这一结论同时适用于紧代表。

有限长度也把 (36.6) 和[第十章](10_formal_jacobian_algebras_and_milnor_numbers.md)的形式商接起来。设 $\mathfrak m=(z_0,\ldots,z_n)$，$J_f$ 是偏导理想。有限维局部商的极大理想幂稳定后由 Nakayama 引理为零，故某个 $\mathfrak m^N$ 包含于 $J_f$。收敛环与形式环模掉各自的 $\mathfrak m^N$ 都只保留同一份有限 Taylor 多项式，偏导生成的理想在这份有限商中也相同，所以两个 Jacobian 商的维数一致。

特别地，$F_{\epsilon,t}$ 连通，整数约化同调仅在第 $n$ 次，且 $\widetilde H_n(F_{\epsilon,t};\mathbb Z)\cong\mathbb Z^{\mu(f)}$。对平面曲线，若链环有 $b$ 个圈，带边界的紧纤维满足 $2-2g_{\!F}-b=1-\mu(f)$，所以亏格为 $g_{\!F}=(\mu(f)-b+1)/2$。[第二十二章](22_plane_brieskorn_milnor_fibers_and_bipartite_spines.md)用二部图直接算出了二项式的同一个公式。孤立性对这一同调集中结论有实质作用，习题 36.5 给出一个不同的纤维。

**命题 36.5（复二次型的盘丛与回归）。** 设 $q(z)=\sum_{j=0}^n z_j^2$，$0<t<\epsilon^2$ 为实数。$F_{\epsilon,t}$ 微分同胚于单位球面 $S^n$ 的切丛中半径 $\sqrt{(\epsilon^2-t)/2}$ 的闭盘丛。它的零截面是在 $t\downarrow0$ 时收缩到原点的实球。沿 $t$ 正绕零一周，回归在 $H_n(F_{\epsilon,t};\mathbb Z)$ 上乘 $(-1)^{n+1}$。

**证明。** 写 $z=x+iy$，其中 $x,y\in\mathbb R^{n+1}$。方程等价于 $x\cdot y=0$ 和 $\|x\|^2-\|y\|^2=t$，且闭球条件成为 $t+2\|y\|^2\le\epsilon^2$。令 $u=x/\|x\|\in S^n$，则 $y\in T_uS^n$，反向公式为
$$
(u,y)\longmapsto \sqrt{t+\|y\|^2}\,u+iy .
\tag{36.7}
$$
这两个光滑公式互逆，并保持边界。将 $y$ 缩为零给出纤维到零截面的变形收缩。零截面的像是 $\sqrt t\,S^n\subset\mathbb R^{n+1}$，连同 $0$ 至 $t$ 的同类球一起组成实闭盘。这个闭盘的边界叫沿正实路径的一个消失球。在本例中它给出中间同调的生成元。Jacobian 商 $\mathcal O_{n+1,0}/(2z_0,\ldots,2z_n)$ 的长度一也给出这个秩。

沿 $t e^{i\theta}$ 选传输 $z\mapsto e^{i\theta/2}z$，它保持球半径。回归为 $z\mapsto-z$，在盘丛上为 $(u,y)\mapsto(-u,-y)$，故零截面上是对径映射。其度数为 $\det(-I_{\mathbb R^{n+1}})=(-1)^{n+1}$，给出所求作用。证毕。

## 36.5 结点圆环的固定边界回归

对 $f(u,v)=uv$，取 $0<\eta<\epsilon^2/2$。以 $u=r e^{i\theta}$ 参数化 $F_{\epsilon,\eta}$，于是 $v=\eta r^{-1}e^{-i\theta}$，且
$$
r_-^2\le r^2\le r_+^2,\qquad
r_\pm^2=\frac{\epsilon^2\pm\sqrt{\epsilon^4-4\eta^2}}2 .
$$
这是闭圆环。球面上靠近 $u=0$ 的装订分支可使用 $v$ 的角度和 $f$ 作圆盘坐标：给定小的 $f$，$|v|^2$ 取上根，再用 $u=f/v$。在另一分支则用 $u$ 的角度。两套坐标都光滑地延伸到 $f=0$，给本例自然的边界标记。

**命题 36.6（结点的一个 Dehn 扭转）。** 选择光滑 $\beta:[r_-,r_+]\to[0,1]$，在靠近 $r_-$ 的一端等于一，在靠近 $r_+$ 的一端等于零。目标值正绕零时，上述边界标记下的回归由圆环映射
$$
(r,\theta)\longmapsto(r,\theta+2\pi\beta(r))
\tag{36.8}
$$
给出。它在 $H_1(F_{\epsilon,\eta};\mathbb Z)$ 上为恒等。在固定边界的同痕类中，它给一个完整的 Dehn 扭转。

**证明。** 目标辐角增加 $s$ 时，取传输 $(u,v)\mapsto(e^{is\beta(r)}u,e^{is(1-\beta(r))}v)$。乘积的相位增加 $s$，并保持两坐标模长。在较小 $r$ 的边界固定 $v$，在较大 $r$ 的边界固定 $u$，所以使用的是上述标记。令 $s=2\pi$ 得 (36.8)。每条圆周被旋转，因此其 $H_1$ 生成元保持。

取从 $r_+$ 到 $r_-$ 且 $\theta$ 恒为零的弧。在普遍覆盖 $[r_-,r_+]\times\mathbb R$ 中，从 $(r_+,0)$ 出发提升，原弧终点为 $(r_-,0)$，回归后的弧终点为 $(r_-,2\pi)$。端点固定的同伦保持这个离散的提升终点。公式 (36.8) 因此检出一次完整扭转，并用从外端到内端的角度增加约定确定符号。证毕。

## 习题

[查看本章题解](SOLUTIONS.md#第三十六章)

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 对 $q(z)=\sum z_j^2$，给出 $q|_{S_\epsilon}:S_\epsilon\to\mathbb C$ 的临界值集合。说明为什么 $|t|=\epsilon^2$ 时纤维与球面相切。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 对 $f(x,y)=x^2+xy^2+y^3$ 求 $\mu(f)$。用配方和一个全纯立方根给出其零曲线的局部参数，并说明为什么原欧氏球上的链环只有一个圈。求紧纤维的亏格。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 对 $q$ 取 $n=2$。写出链环 $K_\epsilon$ 与 $\mathrm{SO}(3)$ 的微分同胚，再由 (36.7) 给出紧纤维的 $H_2$ 及一次正回归对它的作用。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 令 $h$ 为 (36.8) 的圆环回归，$k\in\mathbb Z$。用跨圆环弧的提升区分 $h^k$ 在固定边界意义下的同痕类。再写出容许边界圈转动时的一条从恒等到 $h^k$ 的同痕。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 令 $n\ge1$、$m\ge2$，考察非孤立的 $f(z)=z_0^m$。求其临界集、充分小的非零值的紧纤维及回归在 $H_0$ 上的置换。算出沿零集法向小圈的 $f/|f|$ 的度数。

</div>
