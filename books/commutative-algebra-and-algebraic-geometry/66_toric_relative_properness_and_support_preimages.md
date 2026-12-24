# 第六十六章　环面态射的相对适当性：目标锥的逆像是否被完整覆盖

第五十一章用赋值向量证明了完备扇面恰对应适当的环面簇。对于一般态射，不能只要求源或目标完备：所需的覆盖条件是针对每一张目标仿射图的。我们先证明稠密环面泛点的判据，再用轨道闭包的商扇面处理泛点位于边界的情形，从而得到相对适当性的完整扇面刻画。

## 66.1 目标图上出现哪些源锥

设 $\varphi:N\to N'$ 是格同态，$\Sigma,\Delta$ 分别为源、目标有限有理强凸扇面，且满足第五十章扇面相容条件，于是定义态射
$$
 f:X_\Sigma\longrightarrow X_\Delta.
$$
对目标锥 $\tau$ 定义源的子扇面
$$
 \Sigma_\tau=\{\sigma\in\Sigma:
                     \varphi_\mathbb R(\sigma)\subseteq\tau\}.
 \tag{66.1}
$$
它包含其中各锥的所有面。第五十章的轨道公式表明，$O_\sigma$ 的像位于最小包含 $\varphi(\sigma)$ 的目标锥 $\tau(\sigma)$ 的轨道中。目标仿射图 $U_\tau$ 包含的轨道恰是 $\tau$ 的各面所对应的轨道。因此 $O_\sigma$ 映入 $U_\tau$ 当且仅当 $\tau(\sigma)\preceq\tau$，等价于条件 (66.1)。由于各锥的图含该锥全部面的轨道，得到
$$
 \boxed{f^{-1}(U_\tau)=X_{\Sigma_\tau}
       =\bigcup_{\sigma\in\Sigma_\tau}U_\sigma.}
 \tag{66.2}
$$
这说明局部判断的正确对象不是所有源锥与某个集合取交，而是满足像包含于目标锥的完整子扇面。

## 66.2 适当性的必要条件

**定理。** 上述环面态射 $f$ 适当，当且仅当对每个 $\tau\in\Delta$，
$$
 \boxed{|\Sigma_\tau|
 =\varphi_\mathbb R^{-1}(\tau).}
 \tag{66.3}
$$
左边为相关源锥之并，右边是真实向量空间中锥的全部逆像，可能含直线。包含 $\subseteq$ 由定义显然成立。

先证必要性。假设 $f$ 适当。取任意格向量 $v\in N$ 使 $\varphi(v)\in\tau$，令 $R=k[[t]],K=k((t))$，在源稠密环面上取一参数 $K$ 点
$$
 p(\chi^m)=t^{\langle m,v\rangle}.
$$
目标环面上的点 $f(p)$ 对字符 $\chi^{m'}$ 取值为 $t^{\langle m',\varphi(v)\rangle}$，由于 $\varphi(v)\in\tau$，所有目标单子字符值在 $R$ 中，故它延拓到 $U_\tau$ 的 $R$ 点。适当性使 $p$ 有一个与该目标 $R$ 点相容的源 $R$ 点延拓。其特殊点属于某轨道 $O_\sigma$，而该轨道包含在仿射图 $U_\sigma$ 内；含 DVR 闭点的开子集必为整个谱，所以整个延拓落在 $U_\sigma$。按第五十一章的赋值图判据，$v\in\sigma$。同时这个特殊点的目标像在 $U_\tau$ 中，故由轨道公式 $\varphi(\sigma)\subseteq\tau$。因而 $v\in|\Sigma_\tau|$。

若 $v$ 是满足同一条件的有理向量，乘正整数化为格向量，结论也成立。右侧 $\varphi_\mathbb R^{-1}(\tau)$ 是有理多面锥，其中有理向量密集（可由有理生成元结合非负实系数逼近），而左侧是有限闭锥的并，故包含右侧全部实向量。必要性得证。

## 66.3 泛点在源稠密环面时的充分性

假设 (66.3) 成立，给一个 $k$-代数离散赋值环 $R$、分式域 $K$，以及交换图所需的 $K$ 点 $p:\operatorname{Spec}K\to X_\Sigma$、目标 $R$ 点 $q:\operatorname{Spec}R\to X_\Delta$，满足 $q|_K=f(p)$。

先设 $p$ 在源稠密环面中。用 $\operatorname{ord}_R$ 定义赋值向量 $v_p\in N$：
$$
 \langle m,v_p\rangle=\operatorname{ord}_R(p(\chi^m)).
$$
则目标泛点的赋值向量为 $\varphi(v_p)$，因为拉回字符是 $\chi^{\varphi^*m'}$。任选含目标特殊点的仿射图 $U_\tau$，整个目标 $R$ 点落在此图，所以 $\varphi(v_p)\in\tau$。由 (66.3) 可取 $\sigma\in\Sigma_\tau$ 使 $v_p\in\sigma$。此时源点的所有 $S_\sigma$ 单子字符值均属于 $R$，由这些值定义一个源图的 $R$ 点延拓。

将这个延拓复合 $f$，与原目标 $R$ 点 $q$ 在泛点一致。目标分离，DVR 谱整且泛点稠密，因此两份目标态射相同；具体说等化子是闭子概形，其理想在泛点消失，于是因定义域整而为零。所以源 $R$ 点确实与原交换图相容。源分离又保证延拓唯一。

## 66.4 一般泛点通过商扇面处理

现在允许源泛点位于任意 $O_{\sigma_0}$，记 $\tau_0=\tau(\sigma_0)$ 为最小包含 $\varphi_\mathbb R(\sigma_0)$ 的目标锥。相应目标泛点位于 $O_{\tau_0}$。根据 51.1，两轨道闭包为商扇面的环面簇：
$$
 V(\sigma_0)\cong
 X_{\operatorname{Star}_\Sigma(\sigma_0)},\quad
 V(\tau_0)\cong
 X_{\operatorname{Star}_\Delta(\tau_0)}.
$$
格分别是 $\bar N=N/N_{\sigma_0}$、$\bar N'=N'/N'_{\tau_0}$，其中 $N_{\sigma_0}=N\cap\operatorname{span}\sigma_0$ 等。因为 $\varphi(\sigma_0)\subseteq\tau_0$，格同态下降为 $\bar\varphi:\bar N\to\bar N'$。第五十章的轨道公式给出两轨道环面之间正是这个群同态。目标 $R$ 点因其泛点位于闭子概形 $V(\tau_0)$，整个点也因 $R$ 整而因子分解经过 $V(\tau_0)$。

在商格 $\bar N$ 中，用 $p$ 作为 $O_{\sigma_0}$ 上的环面点，取得赋值向量 $\bar v$。任选目标特殊点的图 $U_\tau$，由于整个目标 $R$ 点落在该图且泛点位于 $O_{\tau_0}$，有 $\tau_0\preceq\tau$。它在目标轨道闭包内的图对应商锥 $\pi'(\tau)$，其中 $\pi':N'_\mathbb R\to\bar N'_\mathbb R$ 为投影。赋值判据给
$$
 \bar\varphi_\mathbb R(\bar v)\in \pi'(\tau).
 \tag{66.4}
$$
我们必须找到含 $\sigma_0$ 且映入 $\tau$ 的源锥 $\eta$，使 $\bar v\in\pi(\eta)$。为此任取 $\bar v$ 的实代表 $w\in N_\mathbb R$。由 (66.4)，$\varphi(w)=t+r$，其中 $t\in\tau,r\in\operatorname{span}_\mathbb R\tau_0$。取 $x\in\operatorname{relint}\sigma_0$。第五十章证明 $\varphi(x)\in\operatorname{relint}\tau_0$。因此对充分大的正整数 $l$，有 $r+l\varphi(x)\in\tau_0$（在 $\operatorname{span}\tau_0$ 中把 $r/l+\varphi(x)$ 看作内点的充分小扰动）。若 $\tau_0=0$，则 $r=0$，结论仍成立。于是
$$
 \varphi(w+lx)=t+r+l\varphi(x)\in\tau.
$$
利用 (66.3)，对每个充分大的 $l$ 有某 $\eta_l\in\Sigma_\tau$ 含 $w+lx$。扇面有限，存在固定锥 $\eta$ 对无穷多个 $l$ 成立。将向量除以 $l$ 取极限（沿这无限子列），因锥闭而得 $x\in\eta$。交 $\sigma_0\cap\eta$ 为 $\sigma_0$ 的面，且含其相对内点，故 $\sigma_0\preceq\eta$。又 $\pi(w+lx)=\bar v$，所以 $\bar v\in\pi(\eta)$，恰是所需商扇面的锥。若 $\sigma_0=0$，上述表述仍有效，且退化为前一节的情况。

现在应用第五十一章的赋值图判据于轨道闭包 $V(\sigma_0)$：$p$ 延拓为该闭包在商锥 $\pi(\eta)$ 的图上的 $R$ 点。复合闭嵌入得到源 $R$ 点的延拓。它的目标像与原 $R$ 点因分离性及泛点一致而相同，且源也分离故唯一。

源、目标都是有限型分离的 $k$-概形，因此 $f$ 也是分离有限型态射；用对 Noether 目标的离散赋值适当性判据（51.3 的相对版本），以上证明给出 $f$ 适当。定理充分性得证。

## 66.5 三个特例的区别

**结构态射。** 若目标为点，目标扇面只有零锥，$\varphi=0$，(66.3) 即 $|\Sigma|=N_\mathbb R$，恢复第五十一章的完备性判据。

**恒等格细分。** 若 $\varphi$ 为格恒等、$\Sigma$ 是 $\Delta$ 的扇面细分，保持支撑并在每个目标锥内覆盖该锥，则 (66.3) 成立。这证明扇面细分态射适当，不必再逐个例子构造整体完备化；它又在稠密环面上恒等，故是适当双有理态射。若删除了某个内部方向的锥而导致支撑不完整，则一般不再适当。

**乘积投影。** 在 $\mathbb A^1\times\mathbb P^1\to\mathbb A^1$ 中，格投影 $\varphi(a,b)=a$，目标正半轴的逆像是完整半平面 $a\ge0$；源扇面由正半轴与两条纵向射线的乘积锥组成，覆盖这一半平面；目标零锥的逆像整条纵直线也由相关源锥覆盖，故适当。若替换成 $\mathbb A^1\times\mathbb A^1$，源只覆盖第一象限，无法覆盖负纵向，故不适当。由此看到，适当性的关键是目标方向的全部提升方向能否在源簇中找到边界极限。

## 习题

<div data-mb-exercise="ch66-ex01">

令 $\mathbb P^1\times\mathbb P^1\to\mathbb P^1$ 为第一因子投影。写出两条目标射线及零锥的逆像支撑，验证 (66.3)。

</div>

<div data-mb-exercise="ch66-ex02">

考虑单项式态射 $\mathbb A^2\to\mathbb A^1$、$(x,y)\mapsto xy$。写出格映射，找一个格赋值向量违反 (66.3)，用 $k((t))$ 点直接解释缺少延拓的原因。

</div>

<div data-mb-exercise="ch66-ex03">

设源扇面完备，目标是某个强凸锥的仿射环面簇。如果格同态与扇面相容，证明该格同态为零，并判断相应态射是否适当。

</div>

<div data-mb-exercise="ch66-ex04">

考虑 $\mathbb A^2$ 作为 $\mathbb P^2$ 的标准仿射图 $U_\tau$ 的开嵌入（格恒等）。给出一个目标锥使 (66.3) 失败，并据此说明开嵌入不适当。

</div>

<div data-mb-exercise="ch66-ex05">

设目标第一象限扇面，源为沿 $(1,1)$ 细分第一象限的扇面，格映射 $\operatorname{diag}(2,3)$。验证相对适当性，判断它是否有限，解释两结论为何不矛盾。

</div>
