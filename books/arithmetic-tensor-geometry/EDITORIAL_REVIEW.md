# 《算术张量几何》文献审阅与扩写提纲

2026 年 12 月 15 日。以下审阅以修订前的十四章稿为基准，
其中的章号和证明状态均指该版本。[修订后目录](README.md) · [修订后证明范围](SOURCES.md)

建议将现有 14 章扩成约 **20 章**。主要工作是补五组理论证明，以及把目前集中在
第 13 章的介绍扩成三个有明确证明终点的案例。20 章是编排估计，工作量主要取决于
模谱平坦、霍奇传输和射影谱高度三组长证明。

## 查到了多少资料

以 OpenAI/math 当日的公开修订为准。官方总目录有 752 篇稿件。下面逐篇列出直接建立、
延伸或应用这套几何的 23 篇原稿，并对读相关 LaTeX、各稿说明和 Lean 目标目录。

| 公开日 | 官方编号 | 稿件数 | 与本书的关系 |
| --- | --- | ---: | --- |
| 11 月 24 日 | [379][cat-379] | 7 | 一篇建立欧氏谱几何，六篇进入计算复杂性和组合 |
| 12 月 12 日 | [382][cat-382]、[383][cat-383]、[384][cat-384] | 12 | 三篇建立算术比较与周期轨道，九篇进入超越、丢番图和解析数论 |
| 12 月 14 日 | [385][cat-385] | 4 | 两篇建立同时比较和射影谱高度，两篇应用到完全幂和强幂数 |

23 篇中有 **6 篇理论主稿、17 篇应用论文**。11 月 23 日的 *VP and VNP are different*
可追溯思路，次日的格网和完全多项式两篇涵盖了其结果。9 月有限张量节省与精确 Fourier
电路、9 月复矩阵乘法的共享指标、10 月矩阵乘法的 $9/4$ 上界，是三组值得补入
文献前史的特定构造。本文核对了原稿的陈述、关键证明入口和形式化范围，证明的重建任务
列在后面。[官方首页][repo] · [公开历史][history] · [9 月 Fourier 前稿][fft-earlier] ·
[9 月矩阵乘法前稿][mm-sept] · [10 月矩阵乘法上界][mm-upper]

## 理论本身回答的六个问题

| 问题 | 原稿给出的工具与结论 |
| --- | --- |
| **能否用几何量度量任意张量的限制？** | 给有限位置集上的所有张量相容的谱评价。共享一个 $q$ 值标签的代价为 $W(S)\log q$，$W$ 是按线段长度归一的均宽。还需证明指定的欧氏平坦确实承载这种评价。位置变化、共享标签复制和给不同位置安排局部映射于是可以放进同一不等式。[欧氏几何][E] |
| **同时允许两类误差，会不会抹掉共享指标的代价？** | 对共享指标积的高张量幂，允许二进整除误差和相对 Frobenius 范数趋零的误差。二进分母位数相对整除精度趋零时，次指数多的线网近似中仍须有一项承担渐近原代价。多项式证书和域迹把这一限制转成数域不同处的近似障碍。[算术张量几何][ATG] |
| **高阶张量能否有类似乘积公式的比较？** | 在全虚数域上，以几何谱值为基准给每个处配置局部张量泛函。局部上界的亏损非负，其加权期望总和受张量高度控制。矩阵可通过 Smith 因子看出整除深度。桥不等式进一步量化移动矩阵两侧时如何消化 Frobenius 范数与算子范数的维数差。[阿代尔比较与霍奇滤过][H] |
| **有限精度的共同读数能否给出所有周期关系的约束？** | 在高度和传输假设下，同一对嵌入可比较一组给定的有限检验。周期原稿据算术轨道估计，将在一个周期矩阵上消失的多项式关系延伸到连通 $2$ 进代数单值群的轨道。轨道维数给出超越次数下界。[霍奇传输 §9][H] · [周期单值化 §§6–8][mon] |
| **能否先固定局部评价，再对所有张量和尺度作比较？** | 在 $\overline{\mathbb Q}$ 上固定一个几何泛函和每个素数处的局部概率律。整张量可在同一个取样中参加若干运算，再取期望。Newton 截面将源自各处的削项组织成一次多项式比较，有限环极限给出按频率区间和精度读取的工具。[同时阿代尔比较][sim] |
| **不同频率区间、不同处的近似能否由一个绝对高度界约束？** | 在 $\mathbb P^1$ 上，把普通接触、额外的高阶读数及其交叠放入共同滤过，得到局部量与无限处二次型的比较。稳定性条件及度量优化控制权重分配。扩大 Galois 域后各项保持一致，误差中没有随被逼近点的次数增长的项。[射影线绝对谱高度][P1] |

从教材角度看，可以始终追问同一件事。两组局部数据需要在同一个张量、同一个标签或
同一组嵌入上比较时，怎样量出它们共同能实现的精度。这个问题分别出现在双误差下界、
周期旗、$abc$ 的共同证书和射影线的交叠中，所用构造各有具体假设。

## 现稿需要补的五组理论证明

| 扩写单元 | 现稿做到哪里 | 新版的完成条件 |
| --- | --- | --- |
| **一　普通谱平坦与模谱平坦** | 第 3 章有比较、移动、复制和均宽，第 7 章有测地延拓及升维矛盾。立方体排除到压缩网络这一步目前引用。 | 分别证明普通谱系统与保持两类误差的模谱系统确实存在。先给平面用到的构造，再在附录重建一般情形。把中间网络的长度、分母位数、整除和范数误差的预算同时写全。普通原稿处理实 Hilbert 空间，Lean 379 的构造限于有限维。[欧氏原稿的存在定理][E] · [ATG §§5、9–15][ATG] · [Lean 379][lean-379] |
| **二　可以直接求值的张量** | 第 10 章引用阿贝尔群码的高斯切割公式。第 14 章已给外幂的有限长度误差和两列公式。 | 把两种求值方法提前到阿代尔比较之前。用群码状态空间、按投影排序的实现和沿线段复制的估计证明高斯切割公式。对评分外幂写出秩二算例，再证明一般的最高权列基期望值。并用 §17 的重复区块矩阵积示范如何将电路转成谱界。高斯切割在此使用群码的结构，普通张量还须满足谱泛函的直和规则。[ATG §17、附录 A–B][ATG] · [Forney–Trott 群码状态空间][forney] |
| **三　阿代尔比较的存在性与桥不等式** | 第 10 章已写随机提升、域迹、局部正则化、共享位贡献及同时选择。初始高度排斥引用最小模平坦和方格提取。 | 补从模比较到方格提取、由保留点进入初始高度估计的关键量词。给出桥不等式及其分母代价的证明，说明有限处和无限处为何能同时抵消。用同一矩阵族对照 Smith 形、共享位的 $\lambda/2$ 项和桥中的 $\frac{\lambda}{2}\log d$。[阿代尔原稿 §2 的 A2–A5、A8–A10][H] |
| **四　霍奇传输和周期轨道** | 第 11 章可核算有限格、条件熵、行测试和有理下降的推论。霍奇状态格、算术传输及轨道共同核仍依赖原稿。 | 将呈示格和传输能量、周期轨道各写一章。至少追完一个低秩过滤的全链条，从有限格截断、同一对嵌入上的读数到轨道计数和次数下界。先做 $\mathbb G_m$ 的代数端点和 Kummer 平移，再说明 Schanuel 的任意复端点为何另需族、专门化和阶数估计。[霍奇原稿 §§3–9][H] · [周期原稿 §§5–8][mon] · [Schanuel §§2–6][S] |
| **五　从频窗到射影高度** | 第 12 章已写同时律的尺度变换、紧性思路、局部两层算例和单区间优化。正文引用全局体积比较。 | 拆成三章。先补 Newton 截面的削项顺序和共同张量。再算有限域读数、同一频窗上的两个 Witt jet，以及 Frobenius 使频率轨道相遇时的重叠。最后从局部枢轴量 $G_v=D_v^0-C_p^0/2$ 走到校准、滤过体积与无限处二次型。先证明可用于强幂数的特例，再处理一般权重、稳定性、度量优化与独立阶数。[同时比较 §2 A5、有限域频窗及 Witt jets][sim] · [射影高度 A–E、W、V][P1] |

五组工作中，三、四、五会改变章节数量。第 10 章与第 11 章各拆成两章，
第 12 章拆成三章，增加四章。两组早期理论在原有章节和技术附录中展开。
目前第 13 章改为格网、$abc$、强幂数三章，再增加两章。全书的目标是让读者
能从定义追到这三处指定的结论，并知道哪些经典输入仍来自已有教材或论文。

### 一个值得提前的算例

取有限阿贝尔群 $A$，记 $q=\lvert A\rvert\ge2$，考虑四个位置上的群码
$C=\{(a,b,a,a+b):a,b\in A\}$。对切口 $S$，其展开矩阵的秩为
$\lvert\pi_S C\rvert\lvert\pi_{S^c}C\rvert/\lvert C\rvert$。固定一侧的投影值后，
另一侧所有可配对的值组成一个陪集。不同的此类陪集互不相交。把行列按这些陪集重排，
每块是全一矩阵，秩为一，因而可用这个计数式在任意底域上求秩。

将四条腿放在一条直线上的四个等距位置，间距为一。顺序 $(1,2,3,4)$ 的三个
非平凡相邻截面的秩为 $(q,q^2,q)$。改成 $(1,3,2,4)$，秩为 $(q,q,q)$。
由高斯切割公式，每段的长度恰贡献一次相应的 $\log q$ 或 $\log(q^2)$。同一个
群码的两个几何值因而是 $4\log q$ 和 $3\log q$。这个算例既能让初学者用线性代数
亲手算出改变位置的收益，也可以接到 Fourier 原稿中出现的四腿码上。
[ATG 附录 A][ATG] · [Fourier 原稿 §2][FFT]

## 哪些应用值得完整展开

### 格网状态和与算术电路

先写三点路径的 $x^{\mathsf T}Yz$，再写一般的图状态和。单项式系数要求同一条边的
两端选择相同的状态，所以系数张量是边标签的乘积。对小电路作中间次数分解，每项有
一个低秩切口。将各边两端放在独立坐标轴上，用同一个谱值比较每项，即使各项的切口不同，
也能计入相加的代价。格网上的平衡切口跨越足够多条边，从而产生差距。

正文的证明终点可定为格网见证 $\mathrm{VP}\ne\mathrm{VNP}$ 的定性版本。路径和二叉树
适合解释为什么公式的递归分割、分支程序中的变量次序、一般电路的中间次数，允许的切口
不同。定量和边界复杂度版本适合作为后续练习或专题。这个案例紧跟欧氏几何，读者可以在
进入数域前看懂相容谱值解决了什么。[Valiant 层级原稿][paths] · [Lean 379][lean-379]

### $abc$ 的共同证书与反例高度

先保留 Mason–Stothers，让读者看见为何每个素数只数一次。正整数情形选许多高度
彼此分离的候选三元组。每个标签有若干整数矩阵探针。若按各处独立选择大小最小的
探针，可得到负的加权和。为使这些局部信息发生关联，再用一个多项式矩阵 $G$，
在所有标签的加权 Witt jets 上同时消掉探针差，并在指定标签恢复单位矩阵。教材中应
实际构造一个小例子的探针和 jet，随后证明有限障碍如何把维数、次数和隐藏位置的
额外几何代价放进同一比较。

正文要给两个准确的终点。直接路线给有反例的对数高度区间数上界。对任意给定
$\varepsilon>0$ 的有效截止值和有理 $\varepsilon$ 的最小乘数，则走三标记直线的
截断 Vojta 路线。后者的单目标构造用许多辅助素数模拟前者的多目标比较。在这个
案例中，$abc$ 的初等归约只是起点，实际的局部到整体证明应写进教材。
[$abc$ 原稿 §2、§§8–13][paper-abc] · [Vojta 原稿 §3–7、附录 A][V] · [Eto 的直接证明导读][eto-abc]

### 强幂数等差数列与绝对谱高度

强幂数的每个素因子至少出现两次。把 $n-d,n,n+d$ 化到由互素分子分母决定的
射影参数，追踪 $p^m\parallel n$ 产生的一阶和第二层读数。依原稿的相应射影覆盖
和区间选择，推导
$d>n^{1-3/\sqrt{10}}/52$。这是完整的高度应用，而且由定义就能理解结论。
同一章可以说明为什么较高次的素因子给更强的高度亏损。

公差 $1,2$ 的排除再用有限计算。宜把对中心的加权截断、两个理想格枚举的完备性、
以及每个候选的 $p\parallel(n-d)$ 证书连在一起讲。官方补充材料分别提供核对记录和
重新枚举的入口，教材可以据此给出可复核的计算附录。[强幂数原稿 §15–16][EMW] ·
[官方计算、表格和证书][emw-code]

### 最有价值的两个进阶专题

**经典 RH 的张量步骤。** 从 Chebyshev 的整数整除界和 Smith 形开始，解释
$\operatorname{diag}(1,p^m)$ 的降秩与降秩深度。再跟踪原稿的三步：反设偏线零点
产生沿一列尺度的素数加权过剩 $P$，阿代尔上界 $U$ 压住每个输出的额外谱增益，
构造 $L$ 用高位数字使同一个增益变大。应明确区分模化张量系数和合并取同一剩余值的
基标签。选 $\mathbb Q$ 情形，写出一个实际的读数与插值估计，并逐个陈述解析与构造输入。
Dedekind 推广、Frobenius 类、Hecke 和 Artin 的范围放在该专题的后半。
[ERH 原稿 §2、§§3–6][ERH] · [Rubinstein 发起的 20 页导读][rubinstein]

**有限域共享标签的组合与算法。** 从向日葵的固定花瓣数证明入手。分部集族编码为词，
重复但未全相同的列需被排除。平面价格把每列测试的代价转成集族大小上界。证明最
值得展开的是与字母表大小无关的测试代价。对照 Fourier 的矩形群码、误差修复和
独立批次下界，可带出两种不同的网络应用，再介绍矩阵乘法三叉架的比值 $6/(8/3)=9/4$。
完整的矩阵乘法下界还有从更快乘法到网络压缩及多批独异性检验的证明责任。
[向日葵原稿第一部分][sun] · [Fourier 原稿][FFT] · [矩阵乘法原稿][MM] · [Zhou §3.2][zhou-html]

## 十七篇应用论文的取舍

“正文”一栏给具体证明的目标。“专题”提供值得深入的一段及明确的依赖。
“索引”给结果、关键入口和阅读要求。下表中的研究结果按原稿陈述。

| 论文与结果 | 用到的结构 | 教材处理 |
| --- | --- | --- |
| [路径、树、格网与 Valiant 层级][paths]。任意域上的严格分离，并有图族分类。 | 正交端点、局部低秩切口、统一谱值。 | 正文证明格网的定性版本。路径和树作为对照。 |
| [Hamilton 回路与永久式][perm]。任意域的有向 Hamilton 多项式以及特征非二的永久式有超多项式电路下界，稿件还给定量的分次边界结论。 | 电路分拆、几何压缩、同一评价压住候选计算。 | 专题读完全多项式与边界模型，接在格网后。 |
| [有限阿贝尔 Fourier 变换][FFT]。合适底域与二元线性门下的对数指数为 $1/2$，包括批次。 | 矩形群码、几何检测、复用预测和修复。 | 专题写出矩形编码与批次问题，注明根单位与阶可逆。 |
| [多带机整数乘法][mult]。固定确定性机器有上界 $n(1+\log n)^{1/2+o(1)}$，匹配的对数指数下界依赖变量计数 Weak ETH。 | 短 Fourier 运算、带上置换与转置；下界另用 SAT 归约。 | 索引并对照模型。10 月 ETH 稿的 $2^{o(v)}$ 上界与这里排除 $2^{O(v^{1-\eta})}$ 的假设是不同数量级。[10 月 ETH 原稿][eth] |
| [矩阵乘法指数][MM]。所有域上的平方指数 $9/4$。 | 三线三叉架、快算法引出的网络压缩；上界已有前稿。 | 专题计算谱比值、解释上界与下界各需的论证。 |
| [向日葵指数界][sun]。固定 $r$ 的上界 $B_r^k$，其中 $\log B_r=O((\log r)^4(\log\log(2r))^{5/2})$。 | 从独立词标签到共享标签的净代价、可纠错的等值测试。 | 专题优先讲平面固定花瓣数，底数随花瓣数变化的细化留给原稿后半。 |
| [复 Schanuel][S]。超越次数不等式及 $e,\pi$ 的代数独立性等推论。 | 相对周期、Kummer 平移和族中的算术轨道、平均消失阶。 | 周期章证明代数端点的对数例，另陈述完整 Schanuel 并推导 $e,\pi$ 的代数独立性。 |
| [阿贝尔簇 Mumford–Tate][MT]。各 $\ell$ 的连通群比较、周期次数及 1-motives 的推广。 | Hecke 点插值和正规化子判据，另需代数群、Faltings 高度。 | 周期章后的研究导读。 |
| [奇 zeta 值][zeta]。$\pi,\zeta(3),\zeta(5),\ldots$ 的代数独立性与 Hoffman 基。 | 迭代积分、实际 $2$ 进 Galois 像的稠密性、周期轨道定理。 | 周期章后的研究导读，精讲一个路径积分例，区分数值结果和加权维数公式。 |
| [Leopoldt 与 Gross–Kuz’min][LGK]。归一化 $p$ 进对数的关系、调节子秩，以及部分 $p$ 进 $L$ 函数的阶与首项。 | 重复区块矩阵积、域迹拼合、Kummer 字符及有限处插值。 | 专题精讲矩阵积障碍如何导向单位的秩问题。 |
| [$p$ 进 Schanuel][pS]。对每个素数，在指数收敛开盘上的完整不等式，稿件另给局部维数公式。 | 同时实现 Taylor jets、Kummer 平移、比较两处的解空间长度。 | 在 $p$ 进对数例后读，标清收敛盘和弱形式的结论。 |
| [有效 $abc$][paper-abc]。正整数的显式界、最小乘数的可计算性，也有数域与移动目标版本。 | 统一 Witt 证书、隐含位置检验、按处选择探针。 | 正文的算术证明样例。 |
| [Vojta 与强 Bombieri–Lang][V]。有界次数点的有效截断及一般型、对数一般型的应用。 | 一目标模拟、对数余切行列式、辅助多项式的接触。 | 用三标记射影线验证有效 $abc$，高维机制作为专题。 |
| [混合 Shimura 上有效 Zilber–Pink][ZP]。最优子簇总次数递归有界，并有指定代数模型中的枚举。 | 典范周期呈示、横截滤过、有限精度比较及度数递归。 | 索引及短案例，标明 Shimura 先修与输出的意义。 |
| [Dedekind zeta 的扩展黎曼假设][ERH]。任意数域的开临界带零点结论，$\mathbb Q$ 给出经典 RH。 | 素数过剩、局部 Frobenius 证书、阿代尔上界与几何读数下界。 | 高级专题优先写经典情形的实际张量步骤。 |
| [Beal 与三阶素数][Beal]。Beal、由此导出的 Fermat、正整数 Nagell–Ljunggren、带符号有理 Catalan。 | 射影双覆盖与局部阶、Eisenstein 整数、有限分类。 | 正文给 Beal 到 Fermat 的推论，专题读一个覆盖和两立方降阶。 |
| [Erdős–Mollin–Walsh 与强幂数间隙][EMW]。排除公差 $1,2$，并给出一般间隙。 | 射影线的频率产品公式、局部两层、理想格枚举。 | 正文证明一般间隙，计算附录追溯排除 $1,2$。 |

## 外部讲义与研究怎样用

- **David Bryant、Paul Tupper。** 先读 2014 年论文的树上界、割多样度表示和 Example 10。
  再看两位作者的讲稿如何把欧氏主定理写成“均宽是谱多样度”。书里应给均宽几何的
  既有出处，然后证明相容的张量谱评价为什么恰好实现这个量。12 月 ATG 原稿也明确引用这项联系。
  [2014 年论文][bryant-paper] · [近期讲稿][bryant-slides] · [Tupper 的引用讨论][tupper-issue] · [线性与次线性多样度][bryant-linear]
- **Huanyi Zhou。** 11 月 28 日公开，12 月 7 日更新 v3。§3–4 给可直接纳入的谱距离、
  多样度、几何中位数、树上刻画与三阶谱区。可加一个等边三角形的练习，区分允许
  一般张量与仅使用两两共享指标的最优值。这给读者一个横向比较，也给三叉架例子直接出处。
  [Zhou 原稿和版本日期][zhou] · [§3–4 全文][zhou-html]
- **Houxi Lü。** 10 月预印本对 OpenAI 上界稿里的共享腿分离给出多项式插值构造。
  推导适用于任意特征下有足够元素的域，并可经代数闭包处理矩阵乘法上界。很适合做一节
  可逐行演算的外部补充，进入 §17 时也能回用。[Lü 的预印本][lu]
- **Avi Wigderson、Jeroen Zuiddam。** 经典半环谱和对偶性用他们的综述统一术语，让正文
  从定理 3.22 出发说明普通的渐近限制。群码章用 Forney–Trott 的两个投影和 trellis
  状态空间作为历史与技术来源。[渐近谱综述作者版][wz] · [群码论文][forney]
- **Michael O. Rubinstein 的 RH 导读。** 12 月 14 日的 v1.1 由 Rubinstein 发起，
  署名的三个模型撰写。先用整数类比讲清 $P,U,L$，再给纸面原稿定位和训练例子。
  Rubinstein 另公布了形式证明的核验记录，两项材料的用途各自明确。
  [导读和版本页][rubinstein] · [导读 PDF][rubinstein-pdf] · [核验记录][rubinstein-check]
- **Tokuhiro Eto、Latent Seminar 和 GCL。** Eto 的 $abc$ 导读用低次数的 Witt 例子解释
  为什么三方向的次数可以同时提高。Hexagon 公示两份导读均主要由 AI 整理。Latent Seminar
  的群读数例与 GCL 对六份来源的依赖定位，可用来设计导读和练习，再回到一手定理。
  [Eto 的 $abc$ 导读][eto-abc] · [Eto 的 ERH 导读][eto-erh] ·
  [Latent Seminar][latent] · [GCL 文献梳理][gcl]
- **《Arithmetic Tensor Geometry Done Right》。** 署名 @perelman020306，102 页、17 章，
  有练习与题解。适合比对本科读者从线性代数进入张量谱的台阶。书中把第 10 章和第三部分
  定位为原稿论证的导读。可把现稿的双误差、阿代尔和算术例子分得更细，并追完
  12 月 14 日后的频窗与高度证明。[书站][done] · [PDF][done-pdf]

## 证明状态的教材注释

- **379。** Lean 给有限维欧氏空间的价格构造和有明确几何假设的均宽定理。格网的精确类
  分离、选定边界模型、Fourier 批次、$\omega=9/4$ 和固定花瓣数等都有相应范围说明。
  定量格网下界、一般多项式乘法的匹配下界及向日葵底数的定量依赖仍应查纸面稿。
  [官方目标说明][lean-379]
- **382。** Comparator 列有复与 $p$ 进 Schanuel、奇 zeta、对数、调节子及周期的
  丢番图逼近结论，包括 $\pi$ 的无理性指数为二，以及固定次数的多项式逼近阶。
  一般双误差界、霍奇比较、周期单值化、阿贝尔簇 Mumford–Tate 是这里最需要
  教材显式陈述、核对与重建的纸面定理。[官方目标说明][lean-382] ·
  [Sutherland 的复超越核验][suth-s] · [其他超越与逼近核验][suth-p]
- **383–384。** Sutherland 对 12 月 12 日修订的经典、有效和高维尖锐 $abc$ 目标完成复核。
  四项最小例外轨迹的不同 Comparator 当时在自动生成的类型类实例常量上给出不同结果。
  ERH 两组目标通过了其公布的检查，覆盖精确的 Dedekind、经典 RH、原始 Dirichlet 字符
  和相应 Hecke、Artin 陈述。读 Artin 时沿用原陈述对开带内零点、极点的位置限制。
  [官方 383][lean-383] · [官方 384][lean-384] · [Sutherland 的 $abc$ 核验][suth-abc] ·
  [ERH 核验][suth-erh] · [Vojta 核验][suth-v] · [Zilber–Pink 核验][suth-zp]
- **385。** Lean 给出 Beal 和 Fermat 的目标证明，Beal 采用另一条论证。强幂数的数值
  和格搜索看单独的计算材料，同时比较与绝对谱高度的全局证明从纸面稿追。
  [官方目标说明][lean-385] · [强幂数计算说明][emw-code]
- **并行研究。** 12 月 7 日 Alpöge 公布的另一条 $abc$/ERH 等路线，及后来公开的正式
  核验，可以作方法史和陈述比对。教材介绍此处的应用时，优先解释该 ATG 证明实际用到
  的对象、约束和不等式。[官方发布日期说明][history] · [Alpöge–Anonymous–Claude 的核验和目标][alpoge]

保持本科线性代数可入门、后半达到研究生证明深度，最先补写第 10 章引用的取方格过程与桥不等式，
同时把群码高斯切割前移。这样后面的 $abc$ 与 ERH 会用到读者已经掌握的比较。
再集中文稿处理霍奇传输和频窗到谱高度两条各有独立技术的论证。

[E]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf
[paths]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/paper.pdf
[perm]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf
[FFT]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf
[mult]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf
[MM]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf
[sun]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf
[ATG]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
[H]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf
[mon]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf
[S]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Schanuels-conjecture-December-11-2026/paper.pdf
[MT]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/paper.pdf
[zeta]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf
[LGK]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf
[pS]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf
[V]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf
[ZP]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf
[ERH]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf
[Beal]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf
[EMW]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf
[sim]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf
[P1]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf
[repo]: https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676
[history]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/history.md
[fft-earlier]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Finite-tensor-savings-and-exact-Fourier-circuits-September-25-2026/main.pdf
[mm-sept]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Complex-Matrix-Multiplication-Below-2.258-and-Rectangular-Bounds-September-24-2026/Complex-Matrix-Multiplication-Below-2.258-and-Rectangular-Bounds-September-24-2026.pdf
[mm-upper]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Matrix-Multiplication-Nine-Fourths-October-2-2026/paper.pdf
[eth]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf
[emw-code]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/verification/computations/README.md
[forney]: https://arxiv.org/abs/cs/0408038
[bryant-paper]: https://doi.org/10.46298/dmtcs.2080
[bryant-slides]: https://www.maths.otago.ac.nz/~dbryant/EuclideanTensorSlides.pdf
[tupper-issue]: https://github.com/mathcommunity/oai-math-revised/issues/99
[bryant-linear]: https://arxiv.org/abs/2412.07092v3
[zhou]: https://arxiv.org/abs/2611.38525v3
[zhou-html]: https://arxiv.org/html/2611.38525v3#S3.SS2
[lu]: https://arxiv.org/abs/2610.18914v1
[wz]: https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf
[rubinstein]: https://www.math.uwaterloo.ca/~mrubinst/openai_erh/
[rubinstein-pdf]: https://www.math.uwaterloo.ca/~mrubinst/openai_erh/openai-rh-guide.pdf
[rubinstein-check]: https://mrubinst.github.io/openai-erh-lean-check/
[eto-abc]: https://hexagonmath.org/2612.01760v1
[eto-erh]: https://hexagonmath.org/2612.01637v1
[latent]: https://lowrank.github.io/latent-seminar/2026-Fall/on-arithmetic-tensor-geometry-and-transcendence
[gcl]: https://grandchallenge.ai/MATH-PROGRAMME/oai26/arithmetic_tensor_geometry/
[done]: https://perelmanai.github.io/atg/
[done-pdf]: https://perelmanai.github.io/atg/book.pdf
[suth-s]: https://math.mit.edu/~drew/schanuel/
[suth-p]: https://math.mit.edu/~drew/leopoldt/
[suth-abc]: https://math.mit.edu/~drew/abc/
[suth-erh]: https://math.mit.edu/~drew/erh/
[suth-v]: https://math.mit.edu/~drew/vojta/
[suth-zp]: https://math.mit.edu/~drew/zilber-pink/
[alpoge]: https://math.mit.edu/~drew/alpoge-anon-claude/
[cat-379]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/CONTENTS.md#family-379
[lean-379]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/379.md
[cat-382]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/CONTENTS.md#family-382
[lean-382]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/382.md
[cat-383]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/CONTENTS.md#family-383
[lean-383]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md
[cat-384]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/CONTENTS.md#family-384
[lean-384]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/384.md
[cat-385]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/CONTENTS.md#family-385
[lean-385]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md
[paper-abc]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/paper.pdf
