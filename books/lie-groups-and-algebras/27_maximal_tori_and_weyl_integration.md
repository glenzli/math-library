# 第二十七章　最大环面怎样给紧群的共轭类作坐标

酉矩阵可以在一组正交特征基中写成对角矩阵，转动特征基就沿着共轭类移动。奇、偶维旋转群和紧辛群也有类似的角度坐标，但平面换位和角度反向的规则各不相同。一套适用于一般紧连通李群的共轭坐标，需要回答三个问题：能否把每个元素搬入同一个环面，怎样数清同一共轭类在环面上的重复，以及换坐标时体积会怎样变。

## 27.1 在紧群上选择双不变度量

本章的 $G$ 是紧连通的有限维实李群，单位元记为 $e$，李代数记为 $\mathfrak g=T_eG$。写 $\exp=\exp_G$，用推论 26.3 的一般李群指数。对 $a\in G$，令 $c_a(g)=aga^{-1}$，定义 $\operatorname{Ad}_a=(dc_a)_e:\mathfrak g\to\mathfrak g$。共轭映射可逆且光滑，链式法则给出 $\operatorname{Ad}_{ab}=\operatorname{Ad}_a\operatorname{Ad}_b$。对 $(a,g)\mapsto c_a(g)$ 在 $g=e$ 处取微分，也说明 $\operatorname{Ad}:G\to\mathrm{GL}(\mathfrak g)$ 光滑。

**引理 27.1（共轭的初速度）。** 对 $X,Y\in\mathfrak g$，有
$$
\left.\frac{d}{ds}\operatorname{Ad}_{\exp(sX)}Y\right|_{s=0}=[X,Y].
$$

**证明。** 记 $X^L,Y^L$ 为对应的左不变场。$X^L$ 的流是 $\varphi_s(g)=g\exp(sX)$，因为用单参数子群的乘法法则求导就得到 $\partial_s\varphi_s(g)=X^L_{\varphi_s(g)}$。在 $e$ 处，将 $Y^L_{\varphi_s(e)}$ 用 $\varphi_{-s}$ 的微分送回 $e$，结果是 $\operatorname{Ad}_{\exp(sX)}Y$。确实，这个微分复合是 $R_{\exp(-sX)}\circ L_{\exp(sX)}$ 在 $e$ 的微分。对任意单位元附近的光滑函数 $f$，该向量对 $f$ 的方向导数等于 $Y^L(f\circ\varphi_{-s})(\varphi_s(e))$。在 $s=0$ 求导，移动取值点给出 $X^L(Y^L f)(e)$，改变被求导的函数给出 $-Y^L(X^L f)(e)$。这正是 $[X^L,Y^L]$ 在 $e$ 处的作用，故得到所述等式。

令 $\langle\, ,\,\rangle_0$ 为 $\mathfrak g$ 上任意正定实内积，用第八章的归一化双侧 Haar 测度 $\mu_G$ 取平均
$$
\langle X,Y\rangle=\int_G\langle\operatorname{Ad}_gX,\operatorname{Ad}_gY\rangle_0\,d\mu_G(g).
$$
非零 $X$ 的对角被积函数处处为正且连续，由紧性得正下界，故平均仍是内积。利用 $g\mapsto ga$ 的换元，得到 $\langle\operatorname{Ad}_a X,\operatorname{Ad}_aY\rangle=\langle X,Y\rangle$。沿 $\exp(sZ)$ 求导，结合引理 27.1 得
$$
\langle[Z,X],Y\rangle+\langle X,[Z,Y]\rangle=0.
$$
因此每个 $\operatorname{ad}_Z:X\mapsto[Z,X]$ 都是斜自伴算子。

将这个内积左平移到 $G$ 的每点，得到光滑的左不变黎曼度量。右平移也等距，因为 $g\exp(uX)a=ga\,c_{a^{-1}}(\exp(uX))$。在 $u=0$ 求导可知，把 $g$ 处的左平移速度 $d(L_g)_eX$ 右移到 $ga$ 后，在 $ga$ 的左平移坐标中正是 $\operatorname{Ad}_{a^{-1}}X$。这个度量的体积密度是双侧不变的，归一化后由命题 8.1 的唯一性知等于 $\mu_G$。

**命题 27.2（紧连通群的指数满射）。** 对每个 $g\in G$，存在 $X\in\mathfrak g$ 使 $g=\exp X$。

**证明。** 取上述双不变度量，记其 Levi-Civita 联络为 $\nabla$。这里用《微分几何》第八章定理 8.5 的无挠、度量相容联络。局部联络因唯一性而在坐标重叠处一致。对任意左不变场 $X^L,Z^L$，所有互相的内积都是常值。用度量相容和无挠，依次得到
$$
\langle\nabla_{X^L}X^L,Z^L\rangle
=-\langle X^L,\nabla_{X^L}Z^L\rangle
=-\tfrac12 Z^L\langle X^L,X^L\rangle
  -\langle X^L,[X^L,Z^L]\rangle=0.
$$
最后一项为零来自 $\operatorname{ad}_Z$ 的斜自伴性。因此 $\nabla_{X^L}X^L=0$，经过 $e$ 且有初速度 $X$ 的测地线是 $s\mapsto\exp(sX)$。

黎曼距离诱导流形拓扑，见《微分几何》命题 12.1，故紧性给距离完备。由同书定理 13.2（Hopf–Rinow），在连通完备的黎曼流形上，$e$ 和 $g$ 可由测地线相连。把参数取在 $[0,1]$，令 $X$ 为起始速度，按测地线初值问题的唯一性，该段就是 $\exp(sX)$，所以 $g=\exp X$。

## 27.2 交换方向怎样长成环面

若 $[X,Y]=0$，则 $\operatorname{Ad}_{\exp(sX)}Y=Y$。这是因为 $\operatorname{Ad}:G\to\mathrm{GL}(\mathfrak g)$ 是同态，由引理 27.1 及推论 26.3 的同态与指数相容式，其左边为 $e^{s\operatorname{ad}_X}Y$，而 $\operatorname{ad}_X Y=0$。再将指数相容式应用于共轭，得 $\exp(sX)$ 与 $\exp(tY)$ 对任意实 $s,t$ 交换。因此 $s\mapsto\exp(sX)\exp(sY)$ 是初速度为 $X+Y$ 的单参数子群，故
$$
\exp(X+Y)=\exp X\exp Y \qquad([X,Y]=0).
$$

把紧连通交换李群称为环面。这和圆的有限直积的定义等价。事实上，若 $A$ 是紧连通交换李群，$\mathfrak a=T_e A$，则上面的指数加法公式用于 $A$，使 $\exp_A$ 成为从 $(\mathfrak a,+)$ 到 $A$ 的李群同态。微分在零处为恒等，像包含单位元的开邻域；因为像是子群且 $A$ 连通，指数满射。其核 $\Lambda$ 闭且离散，故 $A\simeq\mathfrak a/\Lambda$，见定理 6.12。若 $\Lambda$ 的实线性张成空间是真子空间，投影会把这个紧商连续满射到一个正维实向量空间，矛盾。

对实向量空间中的离散闭加法子群 $\Lambda$，任意有界集只含有限个 $\Lambda$ 中的点，理由是紧闭球中的无穷子集必有聚点。若 $\Lambda$ 张成正维的 $\mathfrak a$，取 $\Lambda$ 中最短非零向量 $v$；将任意平行于 $v$ 的格点减去整数倍的 $v$，就知 $\Lambda\cap\mathbb Rv=\mathbb Zv$。$\Lambda$ 正交投影到 $v^\perp$ 后，有界集也只含有限多个投影点。为每个有界投影点取一个原像格点，再减整数倍的 $v$，使平行分量的长度小于 $\|v\|$，所得原像都在有界集。投影后的群张成 $v^\perp$，可递归取其整数基，最后将该基的提升与 $v$ 合并。这些向量组成 $\mathfrak a$ 的一组实基，且每个 $\Lambda$ 的向量由它们整系数生成，因为减去投影上的整数线性组合后只剩 $\mathbb Zv$。维数为零时取空基。由该基，$\mathfrak a/\Lambda\simeq(\mathbb R/\mathbb Z)^{\dim A}\simeq(S^1)^{\dim A}$。

**定理 27.3（最大环面来自最大交换子代数）。** $G$ 中的最大环面是按包含关系极大的环面子群。它们与 $\mathfrak g$ 中按包含关系极大的交换李子代数一一对应。对应为 $T\mapsto T_eT$、$\mathfrak t\mapsto\exp(\mathfrak t)$。特别地，$G$ 中每个元素都属于一个最大环面。

**证明。** 取极大交换李子代数 $\mathfrak t$，存在性来自在有限维空间中选择包含给定交换子代数、维数最大的交换子代数。由指数加法公式，$\exp(\mathfrak t)$ 是连通交换子群。其闭包 $T$ 也是连通交换子群，由第六章引用的闭子群定理具有嵌入李群结构。$T$ 紧，且 $\operatorname{Lie}(T)$ 是交换李代数并含有 $\mathfrak t$，后者由群内曲线 $s\mapsto\exp(sX)$ 在零处的速度读出。极大性给出 $\operatorname{Lie}(T)=\mathfrak t$。指数在包含同态下相容，而紧连通交换群的指数满射，因此 $T=\exp(\mathfrak t)$。

任何包含 $T$ 的环面在单位元的李代数都是含 $\mathfrak t$ 的交换子代数，只能等于 $\mathfrak t$。由其指数满射，这个环面就是 $T$，故 $T$ 极大。反过来若 $T'$ 为最大环面，将 $\operatorname{Lie}(T')$ 扩大为极大交换子代数 $\mathfrak t'$ 后，$\exp(\mathfrak t')$ 是含 $T'$ 的环面，故为 $T'$，于是 $\operatorname{Lie}(T')=\mathfrak t'$。最后，给定 $g\in G$，命题 27.2 给出 $g=\exp X$。将交换子代数 $\mathbb RX$ 扩大为极大交换子代数，就得到含 $g$ 的最大环面。

## 27.3 极值怎样把一个方向送入固定环面

固定一个最大环面 $T$，记 $\mathfrak t=T_eT$。先在 $\mathfrak t$ 内找一个足以识别整张环面的方向。对 $H\in\mathfrak t$，将 $\operatorname{ad}_H$ 复线性延拓到 $\mathfrak g_{\mathbb C}$，所得算子在由实内积诱导的 Hermitian 内积下斜自伴。因为 $[\mathfrak t,\mathfrak t]=0$，Jacobi 恒等式给出这些算子两两交换。取 $\mathfrak t$ 的实基，对相应的有限个斜自伴算子依次在先前的共同特征空间上作谱分解，得到一个共同特征基。于是对每个共同特征方向，任意 $H\in\mathfrak t$ 的特征值形如 $\mathrm i\alpha(H)$，其中 $\alpha:\mathfrak t\to\mathbb R$ 线性。

共同零特征空间是 $\mathfrak t_{\mathbb C}$。事实上，若一个实向量 $X$ 与整个 $\mathfrak t$ 交换，则 $\mathfrak t+\mathbb RX$ 仍是交换子代数，极大性迫使 $X\in\mathfrak t$；复向量则分别对实部和虚部应用此论证。舍去零权后，只剩有限个非零 $\alpha$。取 $H_0\in\mathfrak t$ 避开所有这些 $\alpha$ 的核，就有 $\{X:[H_0,X]=0\}=\mathfrak t$。若没有非零权，任取 $H_0$ 即可。

**定理 27.4（李代数中的共轭与最大环面共轭）。** 每个 $X\in\mathfrak g$ 都可以由某个 $\operatorname{Ad}_g$ 搬到 $\mathfrak t$。任意两个最大环面都由 $G$ 中的一个元素共轭，因而 $G$ 中每个元素都共轭到固定的 $T$ 中。

**证明。** 给定 $X$，实函数 $g\mapsto\langle\operatorname{Ad}_g X,H_0\rangle$ 在紧群 $G$ 上取得最大值，取一个极大点 $g_0$，记 $Z=\operatorname{Ad}_{g_0}X$。对任意 $Y\in\mathfrak g$，沿 $\exp(sY)g_0$ 在 $s=0$ 求导，用引理 27.1 和内积不变性得
$$
0=\langle [Y,Z],H_0\rangle=\langle Y,[Z,H_0]\rangle.
$$
故 $[Z,H_0]=0$，由 $H_0$ 的选择知 $Z\in\mathfrak t$。

令 $T'$ 是另一最大环面，$\mathfrak t'=\operatorname{Lie}(T')$。同样可取 $H_0'\in\mathfrak t'$，使它在 $\mathfrak g$ 中的中心化子为 $\mathfrak t'$。由刚证的结论，可选 $g$ 使 $\operatorname{Ad}_g H_0'\in\mathfrak t$。它的中心化子是 $\operatorname{Ad}_g\mathfrak t'$，这是一个含 $\mathfrak t$ 的交换子代数，故等于 $\mathfrak t$。对指数使用共轭相容，得到 $gT'g^{-1}=T$。再由定理 27.3，每个元素落在某个最大环面中，所以共轭到 $T$ 中。

## 27.4 Weyl 群怎样记录剩下的重复

令 $N_G(T)=\{g:gTg^{-1}=T\}$，称为 $T$ 的正规化子。令 $C_G(a)=\{g:ga=ag\}$，称为元素 $a\in G$ 的中心化子，并用 $C_G(T)=\bigcap_{a\in T}C_G(a)$ 表示逐点固定 $T$ 的共轭元素。它们都是闭子群。对正规化子，取一列正规化元素的极限，对任意 $t\in T$ 用 $T$ 的闭性得到 $gtg^{-1}\in T$，再对逆元使用同一论证，得到等号。这里流形第一可数，故序列足以判闭。由于 $T$ 在其正规化子中正规，定义 Weyl 群 $W=N_G(T)/T$，它由共轭作用在 $T$ 上。

**定理 27.5（Weyl 群与环面上的共轭）。** $W$ 是有限群，且 $C_G(T)=T$，故 $W$ 在 $T$ 上的共轭作用忠实。对任意 $s,t\in T$，$s,t$ 在 $G$ 中共轭当且仅当在同一个 $W$ 轨道内。

**证明。** 若 $X\in T_eN_G(T)$，由指数的包含相容性，$\exp(uX)$ 对每个实 $u$ 都在 $N_G(T)$ 内。所以对 $Y\in\mathfrak t$，$\operatorname{Ad}_{\exp(uX)}Y\in\mathfrak t$，在零处求导给出 $[X,Y]\in\mathfrak t$。对任意 $Z\in\mathfrak t$ 又有 $\langle[X,Y],Z\rangle=\langle X,[Y,Z]\rangle=0$，故 $[X,Y]=0$。$\mathfrak t$ 的极大交换性使 $X\in\mathfrak t$，因此 $T_eN_G(T)=\mathfrak t$。由一般商李群定理，$W$ 为零维李群；它又是紧群 $N_G(T)$ 的连续像，故为有限离散群。

若 $a\in C_G(T)$，取含 $a$ 的最大环面 $T'$。$T$ 和 $T'$ 都是 $C_G(a)$ 中含单位元的连通子群，因此都在 $C_G(a)^0$ 中。后者是中心化子的单位连通分支，是紧连通李群，因为中心化子闭且是李子群，而其单位连通分支也闭。$T$ 与 $T'$ 在这个子群中仍为最大环面，否则会在 $G$ 中有更大的环面。故由定理 27.4，可选 $k\in C_G(a)^0$ 使 $kT'k^{-1}=T$。$a$ 在共轭中保持自身，因而 $a\in T$，这就给出 $C_G(T)=T$。

现在若 $gtg^{-1}=s$，则 $gTg^{-1}$ 与 $T$ 都是 $C_G(s)^0$ 中的最大环面。取 $k\in C_G(s)^0$ 使 $kgTg^{-1}k^{-1}=T$，则 $kg$ 正规化 $T$ 且把 $t$ 送到 $s$，故二者在同一 $W$ 轨道中。反向由 $W$ 的作用定义即得。

## 27.5 共轭映射的 Jacobian 与积分

令 $\mathfrak m=\mathfrak t^\perp$，用 §27.1 的内积取正交补。$\operatorname{Ad}_t$ 对任意 $t\in T$ 保持 $\mathfrak t$ 和 $\mathfrak m$。把 $\mathfrak m$ 左平移到 $g$ 处作为 $G\to G/T$ 的水平空间。若把 $g$ 换成同一陪集中的 $ga$，其中 $a\in T$，右平移将两个水平空间等距对应，且不改变商投影。因此可用商投影微分把水平内积传到 $G/T$ 上。局部截面给出这个度量的光滑性，$G$ 的左作用等距。$T$ 取从 $G$ 限制的度量。于是可以用这两个度量的积密度来量度 $G/T\times T$。

考虑光滑映射
$$
\Psi:G/T\times T\longrightarrow G,\qquad (gT,t)\longmapsto gtg^{-1}.
$$
更换代表元 $g$ 只会在其右侧乘上一个与 $t$ 交换的元素，所以公式良定义；用局部截面可以看出它光滑。在 $(eT,t)$ 处，以 $X\in\mathfrak m$ 作商速度，以 $Y\in\mathfrak t$ 作环面速度，再将输出速度左移回 $e$。共轭方向的速度来自曲线 $u\mapsto t^{-1}\exp(uX)t\exp(-uX)$，等于 $\operatorname{Ad}_{t^{-1}}X-X$。环面方向来自 $u\mapsto t\exp(uY)$，左移后为 $Y$。所以实绝对 Jacobian 是
$$
J(t)=\left|\det\nolimits_{\mathbb R}\!\left(I-\operatorname{Ad}_{t^{-1}}\big|_{\mathfrak m}\right)\right|.
$$
其余 $(gT,t)$ 处用左作用与共轭把这个计算搬过去，两边都是等距映射，故因子相同。$\mathfrak m=\{0\}$ 时取空行列式为 $1$。

称 $J(t)\ne0$ 的 $t\in T$ 为正则环面点，也把与它共轭的群元素称为正则元素。$X\in\mathfrak g$ 属于 $\operatorname{Lie}(C_G(t))$ 当且仅当 $\operatorname{Ad}_t X=X$。必要性由对中心化子内的曲线求导得到。充分性由 $\exp(uX)$ 与 $t$ 交换得到。于是正则恰指 $\operatorname{Lie}(C_G(t))=\mathfrak t$，从而 $C_G(t)^0=T$。确实，$T\subseteq C_G(t)^0$，包含映射的微分是同构，使 $T$ 在其中包含单位元的一个开邻域，故两者由连通性相等。

若 $y=\Psi(g_0T,t_0)$ 且 $t_0$ 正则，由共轭不改变中心化子维数，$y$ 的所有原像的环面分量都是正则的。给定另一原像 $(gT,t)$，有 $g_0^{-1}g\,t\,(g_0^{-1}g)^{-1}=t_0$。对两边取中心化子单位分支，得 $g_0^{-1}g$ 正规化 $T$。故所有原像恰由 $nT\in W$ 给出，写成
$$
(g_0nT,n^{-1}t_0n).
$$
它们按第一分量有恰好 $|W|$ 个。即使某个 $n$ 固定 $t_0$，这个计数也仍成立。

**例题 27.6（半转的完整中心化子）。** 取 $G=\mathrm{SO}(3)$，$T$ 为绕第三轴的旋转，令 $t=\operatorname{diag}(-1,-1,1)$。求 $C_G(t)$，并确定 $\Psi^{-1}(t)$。

**解。** 与 $t$ 交换的矩阵保持特征值 $-1$ 的二维平面及特征值 $1$ 的轴，故形如 $\operatorname{diag}(B,\det B)$，其中 $B\in O(2)$。这样的矩阵都在 $G$ 中且与 $t$ 交换。该中心化子的单位分支是 $T$，所以任何含 $T$ 的环面都在这个单位分支中，$T$ 为最大环面，且 $t$ 正则。$N_G(T)$ 必须保持 $T$ 的公共不动轴，因而有同样的分块形式。反过来这种分块形式将 $T$ 归一化，其中反射块把旋转角反向。因此 $W$ 有两个元素，可用 $e$ 和 $n=\operatorname{diag}(1,-1,-1)$ 表示。虽然 $n$ 固定角度为 $\pi$ 的环面元素，原像仍是两个不同的点 $(T,t)$ 与 $(nT,t)$。

为了做积分，还要检查其余角度是否给体积。$\operatorname{Ad}|_T$ 在 $\mathfrak m_{\mathbb C}$ 上是一族可交换酉算子。依次对其中的非标量算子取特征空间，便得到同时对角化；分解空间维数有限，过程终止。每个共同特征方向的特征值是一个光滑特征标 $\chi:T\to S^1$，因为 $\operatorname{Ad}$ 保持乘法。不存在平凡特征标。否则一个非零共同不变向量对所有 $\operatorname{Ad}_{\exp(uX)}$（$X\in\mathfrak t$）都固定，求导后它的实、虚部都在 $\mathfrak t$ 的李代数中心化子中，应属于 $\mathfrak t_{\mathbb C}$，与它在 $\mathfrak m_{\mathbb C}$ 中矛盾。

因此 $J(t)=0$ 的集合 $S$ 是有限个非平凡特征标的核的并。每个这样的特征标的微分非零，因为 $T$ 连通而零微分与平凡同态的微分相同，按定理 26.5 的唯一性只能给平凡同态。目标是一维圆群，所以微分满射；由平移和常秩局部坐标，其核是余维一的嵌入子流形。于是 $\Psi((G/T)\times S)$ 是低维光滑像的有限并，在 $G$ 的体积下为零。这里可用第十二章的坐标估计来验证：在紧坐标小块上，若源维数 $d$ 小于目标维数 $n$，则有界导数把 $O(h^{-d})$ 个边长 $h$ 的小立方送到直径 $O(h)$ 的小块，总 $n$ 维体积上界为 $O(h^{n-d})$。用可数个坐标紧小块覆盖即可。这也给出 $G$ 中正则部分的开性，因为被排除的像是紧集。

**定理 27.7（Weyl 类积分公式）。** 令 $\mu_G,\mu_T$ 是 $G,T$ 的归一化 Haar 测度。对任意非负 Borel 类函数 $f:G\to[0,\infty]$，有
$$
\int_G f(g)\,d\mu_G(g)
=\frac{1}{|W|}\int_T f(t)J(t)\,d\mu_T(t),
$$
其中右端理解为对加权测度 $J\,d\mu_T$ 积分。对 Borel 可积的实或复值类函数，等式同样成立。

**证明。** 先用未归一化的黎曼体积，分别记为 $dV_G,dV_T,dV_{G/T}$。在正则像上，$\Psi$ 是局部微分同胚。固定一个正则点，取其 $|W|$ 个原像的不交邻域，各自限制为局部微分同胚，再缩到一个共同的目标邻域。由于每个正则点总共只有 $|W|$ 个原像，整个共同邻域恰由这几张片覆盖。逐片作通常的体积换元，再以可数个这样的开邻域覆盖正则像，用不交的 Borel 片相加，得到
$$
|W|\int_G f\,dV_G
=\int_{G/T\times T} f(gtg^{-1})J(t)\,dV_{G/T}(gT)\,dV_T(t).
$$
两边均可补回奇异部分，左边因为奇异像零测，右边因为该处加权测度为零。对非负函数可以直接应用 Tonelli 定理；由类不变性，右端是 $\operatorname{Vol}(G/T)\int_T f(t)J(t)\,dV_T(t)$。

归一化所需的体积关系来自商投影的局部积。令 $s:U\to G$ 为一个局部截面，定理 6.10 给出微分同胚 $(x,a)\mapsto s(x)a$ 从 $U\times T$ 到 $p^{-1}(U)$。在垂直方向，微分是 $T$ 的左平移，因而等距。在基方向，微分的水平分量通过 $dp$ 被等距地送到原来的基向量，因为 $p(s(x)a)=x$。所以相对于商切空间与环面切空间的积正交标架、以及 $G$ 的水平垂直正交标架，微分是块下三角且两个对角块等距，绝对行列式为一。对基空间上的不交 Borel 片逐片作局部积换元，即得
$$
\operatorname{Vol}(G)=\operatorname{Vol}(G/T)\operatorname{Vol}(T).
$$
归一化的 $dV_G,dV_T$ 分别就是 $\mu_G,\mu_T$。代入体积关系即得公式。对一般可积类函数，先对 $|f|$ 应用非负情形，确认右端也可积，再取正负部或实虚部。

**例题 27.8（重新读出酉群的角度权重）。** 对 $G=\mathrm U(n)$，取对角酉矩阵的环面 $T$，写 $t=\operatorname{diag}(z_1,\ldots,z_n)$。对角矩阵的公共一维特征空间是 $n$ 条坐标轴，所以与 $T$ 交换的酉矩阵只能是对角的，正规化元素则恰能置换这些轴。由此 $T$ 为最大环面，$W\simeq S_n$。在李代数模去对角方向后，每一对 $a<b$ 给出一张由非对角分量表示的实二维平面，$\operatorname{Ad}_{t^{-1}}$ 在这张平面上的复乘因子为 $z_b/z_a$。所以该平面在行列式中的因子为 $|1-z_b/z_a|^2=|z_a-z_b|^2$，累乘后即得到第十二章的分母 $n!$ 与全部角度权重。正交群和紧辛群的相应平面积因子见第二十二至二十四章。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1（连通性在哪一步用到）。** 取 $G=O(2)$ 与其旋转环面 $T=\mathrm{SO}(2)$。证明有一个非空开集，其元素都无法共轭到 $T$ 中。取该开集的指示函数，说明此例中仅在 $T$ 上积分为什么无法复原全群的类积分。

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2（$\mathrm{SU}(2)$ 的两个 Weyl 选项）。** 令 $T$ 为 $\mathrm{SU}(2)$ 中的对角环面，写 $t(\theta)=\operatorname{diag}(e^{\mathrm i\theta},e^{-\mathrm i\theta})$。求 $W$ 的作用与 $J(t(\theta))$，并用 Weyl 公式计算 $\int_{\mathrm{SU}(2)}|\operatorname{tr}g|^2\,d\mu_G(g)$。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3（一组特征值重合时）。** 在 $\mathrm U(3)$ 的对角环面中，先求 $t=\operatorname{diag}(1,e^{2\pi\mathrm i/3},e^{4\pi\mathrm i/3})$ 的 $J(t)$。再取 $s=\operatorname{diag}(1,1,z)$，其中 $|z|=1$ 且 $z\ne1$。求 $C_G(s)$ 的维数，并从共轭映射中给出一个无穷纤维的见证。

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4（两份 Weyl 数据作直积）。** 设 $G_1,G_2$ 为紧连通李群，$T_i$ 是 $G_i$ 中的最大环面。证明 $T_1\times T_2$ 是 $G_1\times G_2$ 的最大环面，求出其 Weyl 群和 $J(t_1,t_2)$ 与两组原来数据的关系。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5（双覆盖怎样传递角度权重）。** 记 $\rho:\mathrm{SU}(2)\to\mathrm{SO}(3)$ 为第七章的双覆盖，$T$ 是 $\mathrm{SU}(2)$ 的对角环面，$T'=\rho(T)$。证明正规化子的商群经 $\rho$ 给出同构 $N_{\mathrm{SU}(2)}(T)/T\simeq N_{\mathrm{SO}(3)}(T')/T'$。比较两边 Weyl 公式中的环面 Jacobian 和归一化角度测度。

</div>
